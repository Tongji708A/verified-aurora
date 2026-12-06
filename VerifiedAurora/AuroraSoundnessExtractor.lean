import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Aurora batches polynomial openings with a random-oracle challenge and reads
the answers as a short Vandermonde system. A unit gap between challenges
forces every error coefficient to zero. The boundary identity rebuilds an
opening from its quotient, while a product-ring gap `(1, 0)` leaves a
nonzero kernel.
-/

namespace VerifiedAurora.AuroraSoundnessExtractor

variable {R : Type*} [CommRing R]

/-- Degree-at-most-two batch polynomial in the random-oracle challenge. -/
def batchPoly (e0 e1 e2 γ : R) : R :=
  e0 + γ * e1 + γ ^ 2 * e2

lemma vandermonde_row_diff (e0 e1 e2 γa γb : R) :
    batchPoly e0 e1 e2 γa - batchPoly e0 e1 e2 γb =
      (γa - γb) * (e1 + (γa + γb) * e2) := by
  unfold batchPoly
  ring

lemma two_query_difference (e0 e1 γ1 γ2 : R)
    (h1 : e0 + γ1 * e1 = 0) (h2 : e0 + γ2 * e1 = 0) :
    (γ1 - γ2) * e1 = 0 := by
  calc
    (γ1 - γ2) * e1 = (e0 + γ1 * e1) - (e0 + γ2 * e1) := by ring
    _ = 0 := by rw [h1, h2, sub_self]

lemma unit_clears_factor (u δ x : R) (hu : u * δ = 1) (hx : δ * x = 0) :
    x = 0 := by
  calc
    x = 1 * x := by rw [one_mul]
    _ = (u * δ) * x := by rw [hu]
    _ = u * (δ * x) := by rw [mul_assoc]
    _ = u * 0 := by rw [hx]
    _ = 0 := mul_zero u

/-- Two batches and a unit challenge gap kill both error terms. -/
theorem aurora_two_query_batch_extract (e0 e1 γ1 γ2 inv : R)
    (h1 : e0 + γ1 * e1 = 0) (h2 : e0 + γ2 * e1 = 0)
    (hinv : inv * (γ1 - γ2) = 1) : e1 = 0 ∧ e0 = 0 := by
  have he1 : e1 = 0 :=
    unit_clears_factor inv (γ1 - γ2) e1 hinv
      (two_query_difference e0 e1 γ1 γ2 h1 h2)
  have he0 : e0 = 0 := by rw [← h1, he1, mul_zero, add_zero]
  exact ⟨he1, he0⟩

lemma scaled_linear_row (e0 e1 e2 γa γb u : R)
    (ha : batchPoly e0 e1 e2 γa = 0) (hb : batchPoly e0 e1 e2 γb = 0)
    (hu : u * (γa - γb) = 1) : e1 + (γa + γb) * e2 = 0 := by
  have hdiff : (γa - γb) * (e1 + (γa + γb) * e2) = 0 := by
    calc
      (γa - γb) * (e1 + (γa + γb) * e2) =
          batchPoly e0 e1 e2 γa - batchPoly e0 e1 e2 γb := by
        rw [vandermonde_row_diff]
      _ = 0 := by rw [ha, hb, sub_self]
  exact unit_clears_factor u (γa - γb) (e1 + (γa + γb) * e2) hu hdiff

lemma reduced_rows_differ (e1 e2 γ0 γ1 γ2 : R)
    (r01 : e1 + (γ1 + γ0) * e2 = 0) (r02 : e1 + (γ2 + γ0) * e2 = 0) :
    (γ2 - γ1) * e2 = 0 := by
  calc
    (γ2 - γ1) * e2 =
        (e1 + (γ2 + γ0) * e2) - (e1 + (γ1 + γ0) * e2) := by ring
    _ = 0 := by rw [r02, r01, sub_self]

/-- Three Vandermonde rows with unit gaps force every coefficient to zero. -/
theorem aurora_three_query_batch_extract
    (e0 e1 e2 γ0 γ1 γ2 u01 u02 u12 : R)
    (h0 : e0 + γ0 * e1 + γ0 ^ 2 * e2 = 0)
    (h1 : e0 + γ1 * e1 + γ1 ^ 2 * e2 = 0)
    (h2 : e0 + γ2 * e1 + γ2 ^ 2 * e2 = 0)
    (hu01 : u01 * (γ1 - γ0) = 1) (hu02 : u02 * (γ2 - γ0) = 1)
    (hu12 : u12 * (γ2 - γ1) = 1) : e2 = 0 ∧ e1 = 0 ∧ e0 = 0 := by
  have p0 : batchPoly e0 e1 e2 γ0 = 0 := by simpa [batchPoly] using h0
  have p1 : batchPoly e0 e1 e2 γ1 = 0 := by simpa [batchPoly] using h1
  have p2 : batchPoly e0 e1 e2 γ2 = 0 := by simpa [batchPoly] using h2
  have r01 := scaled_linear_row e0 e1 e2 γ1 γ0 u01 p1 p0 hu01
  have r02 := scaled_linear_row e0 e1 e2 γ2 γ0 u02 p2 p0 hu02
  have he2 : e2 = 0 :=
    unit_clears_factor u12 (γ2 - γ1) e2 hu12
      (reduced_rows_differ e1 e2 γ0 γ1 γ2 r01 r02)
  have he1 : e1 = 0 := by rw [he2, mul_zero, add_zero] at r01; exact r01
  have he0 : e0 = 0 := by rw [← h0, he1, he2]; ring
  exact ⟨he2, he1, he0⟩

/-- An affine boundary check rebuilds the opened value from the quotient. -/
theorem boundary_quotient_reconstruct (f_z v z a q_z : R)
    (h : f_z - v = (z - a) * q_z) : f_z = v + (z - a) * q_z := by
  calc
    f_z = v + (f_z - v) := by ring
    _ = v + (z - a) * q_z := by rw [h]

/-- Vanishing errors make the batched opening succeed at every challenge. -/
theorem aurora_batch_completeness (e0 e1 e2 γ : R)
    (h0 : e0 = 0) (h1 : e1 = 0) (h2 : e2 = 0) :
    batchPoly e0 e1 e2 γ = 0 := by
  unfold batchPoly
  rw [h0, h1, h2, mul_zero, mul_zero, add_zero, add_zero]

/-- The gap `(1, 0)` in `ℤ × ℤ` does not force the error pair to vanish. -/
theorem nonunit_batch_obstruction :
    ∃ γ0 γ1 e0 e1 : ℤ × ℤ,
      e0 + γ1 * e1 = 0 ∧ e0 + γ0 * e1 = 0 ∧ γ1 - γ0 = (1, 0) ∧
        ¬ (e0 = 0 ∧ e1 = 0) := by
  refine ⟨(0, 0), (1, 0), (0, 0), (0, 1), rfl, rfl, rfl, ?_⟩
  intro h
  exact absurd h.2 (by decide : ((0, 1) : ℤ × ℤ) ≠ 0)

end VerifiedAurora.AuroraSoundnessExtractor
