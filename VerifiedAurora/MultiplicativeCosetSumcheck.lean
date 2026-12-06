import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

open Finset BigOperators

namespace VerifiedAurora.MultiplicativeCosetSumcheck

/-!
Aurora (EUROCRYPT 2019) splits a polynomial on a multiplicative coset `H` as
`f(X) = c₀ + X · g(X) + Z_H(X) · h(X)`, with `Z_H` vanishing on `H`.
When `deg(g) ≤ |H| - 2`, the shifted powers `X^{k+1}` sum to `0` over `H`,
so `∑ a ∈ H, f a = |H| · c₀`.
-/

variable {R : Type*} [CommRing R]

/-- The vanishing factor `Z_H` contributes nothing to a sum supported on `H`. -/
theorem sum_ZH_mul_zero (H : Finset R) (Z_H h : R → R)
    (hZ : ∀ a ∈ H, Z_H a = 0) :
    ∑ a ∈ H, Z_H a * h a = 0 := by
  refine sum_eq_zero ?_
  intro a ha
  rw [hZ a ha, zero_mul]

/-- Univariate sumcheck: the sum of `f` over `H` equals `|H| · c₀`. -/
theorem aurora_univariate_sumcheck_decomp
    (H : Finset R) (Z_H g h f : R → R) (c0 : R)
    (hZ : ∀ a ∈ H, Z_H a = 0)
    (hg : ∑ a ∈ H, a * g a = 0)
    (hf : ∀ a ∈ H, f a = c0 + a * g a + Z_H a * h a) :
    ∑ a ∈ H, f a = (H.card : R) * c0 := by
  have hrewrite :
      ∑ a ∈ H, f a = ∑ a ∈ H, (c0 + a * g a + Z_H a * h a) := by
    refine sum_congr rfl ?_
    intro a ha
    exact hf a ha
  rw [hrewrite, sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, hg,
    sum_ZH_mul_zero H Z_H h hZ, add_zero, add_zero]

/-- Recover `c₀` from the sum once `|H|` is invertible via `inv_card`. -/
theorem aurora_sumcheck_recover_mean
    (H : Finset R) (Z_H g h f : R → R) (c0 inv_card μ : R)
    (hZ : ∀ a ∈ H, Z_H a = 0)
    (hg : ∑ a ∈ H, a * g a = 0)
    (hf : ∀ a ∈ H, f a = c0 + a * g a + Z_H a * h a)
    (hinv : inv_card * (H.card : R) = 1)
    (hμ : ∑ a ∈ H, f a = μ) :
    c0 = inv_card * μ := by
  have hcardμ : (H.card : R) * c0 = μ := by
    rw [← aurora_univariate_sumcheck_decomp H Z_H g h f c0 hZ hg hf, hμ]
  calc
    c0 = 1 * c0 := by rw [one_mul]
    _ = (inv_card * (H.card : R)) * c0 := by rw [← hinv]
    _ = inv_card * ((H.card : R) * c0) := by rw [mul_assoc]
    _ = inv_card * μ := by rw [hcardμ]

/--
Power sums of `(1, ω, -1, -ω)` with `ω ^ 2 = -1`. Degrees `1`, `2`, and `3`
(at most `|H| - 1`) sum to `0`, while degree `|H| = 4` sums to `4`.
-/
theorem roots_of_unity_order4_power_sums {ω : R} (hω : ω ^ 2 = -1) :
    (1 : R) + ω + (-1) + (-ω) = 0 ∧
      1 ^ 2 + ω ^ 2 + (-1) ^ 2 + (-ω) ^ 2 = 0 ∧
        1 ^ 3 + ω ^ 3 + (-1) ^ 3 + (-ω) ^ 3 = 0 ∧
          1 ^ 4 + ω ^ 4 + (-1) ^ 4 + (-ω) ^ 4 = 4 := by
  have hω3 : ω ^ 3 = -ω := by rw [pow_succ, hω]; ring
  have hω4 : ω ^ 4 = 1 := by rw [show ω ^ 4 = (ω ^ 2) * (ω ^ 2) by ring, hω]; ring
  have hn2 : (-ω) ^ 2 = -1 := by rw [show (-ω) ^ 2 = ω ^ 2 by ring, hω]
  have hn3 : (-ω) ^ 3 = ω := by rw [show (-ω) ^ 3 = -(ω ^ 3) by ring, hω3]; ring
  have hn4 : (-ω) ^ 4 = 1 := by rw [show (-ω) ^ 4 = ω ^ 4 by ring, hω4]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ring
  · rw [hω, hn2]; ring
  · rw [hω3, hn3]; ring
  · rw [hω4, hn4]; ring

/--
Sharpness of `deg(g) ≤ |H| - 2`. On `H = {1, -1}` (`|H| = 2`), `g(X) = X` has
degree `|H| - 1`, so `X · g(X) = X ^ 2` and `1 ^ 2 + (-1) ^ 2 = 2`.
With `c₀ = 0` one has `|H| · c₀ = 0`, but `∑ f = 2`.
-/
theorem degree_overflow_sumcheck_forgery_witness :
    ∃ (H : Finset ℤ) (g f : ℤ → ℤ) (c0 : ℤ),
      H.card = 2 ∧ c0 = 0 ∧ (H.card : ℤ) * c0 = 0 ∧
        (∀ a ∈ H, f a = c0 + a * g a) ∧
          ∑ a ∈ H, a * g a = 2 ∧ ∑ a ∈ H, f a = 2 ∧
            ∑ a ∈ H, f a ≠ (H.card : ℤ) * c0 := by
  let H : Finset ℤ := insert (-1) {1}
  let g : ℤ → ℤ := fun a => a
  let c0 : ℤ := 0
  let f : ℤ → ℤ := fun a => c0 + a * g a
  have hmem : (-1 : ℤ) ∉ ({1} : Finset ℤ) := by
    rw [mem_singleton]; decide
  have hcard : H.card = 2 := by
    rw [card_insert_of_notMem hmem, card_singleton]
  have hprod : (H.card : ℤ) * c0 = 0 := by simp [hcard, c0]
  have hsumg : ∑ a ∈ H, a * g a = 2 := by
    rw [sum_insert hmem, sum_singleton]; decide
  have hsumf : ∑ a ∈ H, f a = 2 := by simpa [f, c0, g] using hsumg
  have hne : ∑ a ∈ H, f a ≠ (H.card : ℤ) * c0 := by
    rw [hsumf, hprod]; decide
  exact ⟨H, g, f, c0, hcard, rfl, hprod, fun _ _ => rfl, hsumg, hsumf, hne⟩

end VerifiedAurora.MultiplicativeCosetSumcheck
