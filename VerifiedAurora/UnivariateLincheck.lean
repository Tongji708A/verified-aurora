import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedAurora.UnivariateLincheck

/-!
Aurora's univariate lincheck reduces an R1CS matrix-vector claim `w = M z`
to one inner product against verifier weights `r`. Summation swaps the row
weights with the witness, so a satisfying assignment has residual zero.
The three matrices are batched by public coefficients, and two challenges
extract both rows of a length-2 opening.
-/

variable {R : Type*} [CommRing R]

lemma sum_fin_succ {n : ℕ} (f : Fin (n + 1) → R) :
    ∑ a : Fin (n + 1), f a = f 0 + ∑ i : Fin n, f i.succ := by
  simp [Fin.univ_succ, Finset.sum_map]

lemma left_mul_sum {n : ℕ} (c : R) (f : Fin n → R) :
    c * ∑ i : Fin n, f i = ∑ i : Fin n, c * f i := by
  induction n with
  | zero => rw [Fintype.sum_empty, Fintype.sum_empty, mul_zero]
  | succ n ih =>
    rw [sum_fin_succ f, mul_add, ih]
    rw [← sum_fin_succ fun i => c * f i]

lemma sum_right_mul {n : ℕ} (f : Fin n → R) (c : R) :
    (∑ i : Fin n, f i) * c = ∑ i : Fin n, f i * c := by
  induction n with
  | zero => rw [Fintype.sum_empty, Fintype.sum_empty, zero_mul]
  | succ n ih =>
    rw [sum_fin_succ f, add_mul, ih]
    rw [← sum_fin_succ fun i => f i * c]

lemma sum_comm_fin {m n : ℕ} (f : Fin m → Fin n → R) :
    ∑ a : Fin m, ∑ b : Fin n, f a b = ∑ b : Fin n, ∑ a : Fin m, f a b := by
  induction m with
  | zero => simp [Finset.sum_const_zero]
  | succ m ih =>
    rw [sum_fin_succ fun a => ∑ b : Fin n, f a b, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [← sum_fin_succ fun a => f a b]

/-- Weighted rows equal the witness against the weighted columns. -/
theorem lincheck_transpose_identity {m n : ℕ}
    (M : Fin m → Fin n → R) (r : Fin m → R) (z : Fin n → R) :
    ∑ a : Fin m, r a * (∑ b : Fin n, M a b * z b) =
      ∑ b : Fin n, (∑ a : Fin m, r a * M a b) * z b := by
  have hrows :
      ∑ a : Fin m, r a * (∑ b : Fin n, M a b * z b) =
        ∑ a : Fin m, ∑ b : Fin n, (r a * M a b) * z b := by
    refine Finset.sum_congr rfl ?_
    intro a _
    rw [left_mul_sum (r a) fun b => M a b * z b]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [mul_assoc]
  rw [hrows, sum_comm_fin fun a b => (r a * M a b) * z b]
  refine Finset.sum_congr rfl ?_
  intro b _
  rw [← sum_right_mul (fun a => r a * M a b) (z b)]

/-- A satisfying witness makes the univariate lincheck residual zero. -/
theorem lincheck_completeness {m n : ℕ}
    (M : Fin m → Fin n → R) (w : Fin m → R) (z : Fin n → R) (r : Fin m → R)
    (h : ∀ a : Fin m, w a = ∑ b : Fin n, M a b * z b) :
    ∑ a : Fin m, r a * w a -
        ∑ b : Fin n, (∑ a : Fin m, r a * M a b) * z b = 0 := by
  have hsum :
      ∑ a : Fin m, r a * w a =
        ∑ a : Fin m, r a * (∑ b : Fin n, M a b * z b) := by
    refine Finset.sum_congr rfl ?_
    intro a _
    exact congrArg (fun t => r a * t) (h a)
  rw [hsum, lincheck_transpose_identity M r z, sub_self]

/-- Public coefficients batch the three R1CS matrix claims. -/
theorem lincheck_alpha_power_batch
    (L R_rhs : Fin 3 → R) (α1 α2 α3 : R)
    (h : ∀ i : Fin 3, L i = R_rhs i) :
    α1 * L 0 + α2 * L 1 + α3 * L 2 =
      α1 * R_rhs 0 + α2 * R_rhs 1 + α3 * R_rhs 2 := by
  rw [h 0, h 1, h 2]

/-- Two distinct challenges extract both rows of a length-2 lincheck. -/
theorem lincheck_two_challenge_row_extract
    (w Az : Fin 2 → R) (α_0 α_1 inv : R)
    (h0 : (w 0 - Az 0) + α_0 * (w 1 - Az 1) = 0)
    (h1 : (w 0 - Az 0) + α_1 * (w 1 - Az 1) = 0)
    (hinv : inv * (α_1 - α_0) = 1) :
    w 1 = Az 1 ∧ w 0 = Az 0 := by
  set d0 : R := w 0 - Az 0
  set d1 : R := w 1 - Az 1
  have h0' : d0 + α_0 * d1 = 0 := h0
  have h1' : d0 + α_1 * d1 = 0 := h1
  have hdiff : (α_1 - α_0) * d1 = 0 := by
    have hsub : (d0 + α_1 * d1) - (d0 + α_0 * d1) = 0 := by
      rw [h1', h0', sub_self]
    have hring : (d0 + α_1 * d1) - (d0 + α_0 * d1) = (α_1 - α_0) * d1 := by
      ring
    rwa [hring] at hsub
  have hd1 : d1 = 0 := by
    calc
      d1 = 1 * d1 := by rw [one_mul]
      _ = (inv * (α_1 - α_0)) * d1 := by rw [hinv]
      _ = inv * ((α_1 - α_0) * d1) := by rw [mul_assoc]
      _ = inv * 0 := by rw [hdiff]
      _ = 0 := mul_zero inv
  have hd0 : d0 = 0 := by
    simpa [hd1] using h0'
  constructor
  · exact sub_eq_zero.mp hd1
  · exact sub_eq_zero.mp hd0

end VerifiedAurora.UnivariateLincheck
