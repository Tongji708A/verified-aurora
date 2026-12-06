# Verified Aurora in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-aurora/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-aurora/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Aurora: Transparent Succinct Arguments for R1CS* by Eli Ben-Sasson, Alessandro Chiesa, Michael Riabzev, Nicholas Spooner, Madars Virza, and Nicholas P. Ward (EUROCRYPT 2019, LNCS 11476, pp. 103–128 / [IACR ePrint 2018/828](https://eprint.iacr.org/2018/828)), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Aurora** (32 machine-checked declarations across 4 modules, kernel trust level 0):

- **Multiplicative Subgroup Univariate Sumcheck (`MultiplicativeCosetSumcheck.lean`)**: Formalizes Aurora's core Lemma 5.4 decomposition `f(X) = c_0 + X g(X) + Z_H(X) h(X)` over a multiplicative subgroup `H` where `∑_{a ∈ H} a^k = 0` (`1 ≤ k < |H|`) and `∀ a ∈ H, Z_H(a) = 0`, proving `∑_{a ∈ H} f(a) = |H| · c_0`.
- **Univariate R1CS Lincheck (`UnivariateLincheck.lean`)**: Proves the matrix-transpose double-sum identity `∑_{a ∈ H} r(a) (∑_{b ∈ H} M(a, b) z(b)) = ∑_{b ∈ H} (∑_{a ∈ H} r(a) M(a, b)) z(b)` reducing linear R1CS consistency to univariate sumcheck.
- **Univariate Hadamard Rowcheck (`UnivariateRowcheck.lean`)**: Proves that `Az(X) · Bz(X) - Cz(X) = Z_H(X) · Q(X)` with `Z_H(X) = ∏_{a ∈ H} (X - a)` forces exact pointwise R1CS gate satisfaction `Az(a) · Bz(a) = Cz(a)` for every `a ∈ H`.
- **Batching Soundness Extractors (`AuroraSoundnessExtractor.lean`)**: Proves multi-challenge Vandermonde batching extractors over arbitrary commutative rings with explicit unit differences.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Univariate sumcheck `f(X) = c_0 + X g(X) + Z_H(X) h(X)` over multiplicative roots of unity | `sum_ZH_mul_zero`, `aurora_univariate_sumcheck_decomp`, `aurora_sumcheck_recover_mean`, `roots_of_unity_order4_power_sums`, `degree_overflow_sumcheck_forgery_witness` | [`MultiplicativeCosetSumcheck.lean`](VerifiedAurora/MultiplicativeCosetSumcheck.lean) |
| Bilinear R1CS matrix transpose reduction `∑ r(a)(M z)(a) = ∑ (M^T r)(b) z(b)` | `sum_fin_succ`, `left_mul_sum`, `sum_right_mul`, `sum_comm_fin`, `lincheck_transpose_identity`, `lincheck_completeness`, `lincheck_alpha_power_batch`, `lincheck_two_challenge_row_extract` | [`UnivariateLincheck.lean`](VerifiedAurora/UnivariateLincheck.lean) |
| Hadamard rowcheck quotient identity `Az(X) Bz(X) - Cz(X) = Z_H(X) Q(X)` | `vanishProd_zero_on_domain`, `rowcheck_quotient_implies_r1cs`, `vanish_pair_as_sq`, `vanish_signed_unit`, `coset_two_vanish_value`, `rowcheck_shifted_coset_nonzero`, `rowcheck_linear_combination`, `rowcheck_scale`, `rowcheck_sub` | [`UnivariateRowcheck.lean`](VerifiedAurora/UnivariateRowcheck.lean) |
| Division-free Vandermonde batching and low-degree consistency extractors | `vandermonde_row_diff`, `two_query_difference`, `unit_clears_factor`, `aurora_two_query_batch_extract`, `scaled_linear_row`, `reduced_rows_differ`, `aurora_three_query_batch_extract`, `boundary_quotient_reconstruct`, `aurora_batch_completeness`, `nonunit_batch_obstruction` | [`AuroraSoundnessExtractor.lean`](VerifiedAurora/AuroraSoundnessExtractor.lean) |

Total machine-checked declarations audited: **32** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization of Aurora's transparent R1CS IOP, three verification subtleties surfaced and were formally resolved:

1. **Sumcheck Forgery Under Missing Remainder Degree Bound `deg(g) < |H|` ([`MultiplicativeCosetSumcheck.lean`](VerifiedAurora/MultiplicativeCosetSumcheck.lean))**:
   - **Open Problem During Verification**: Aurora's multiplicative-subgroup sumcheck decomposes `f(X) = g(X) + c · X^{|H|-1}` (or `c` in the constant term on multiplicative `H`) modulo `Z_H(X)`. If the low-degree test omits `deg(g) < |H| - 1`, a high-degree monomial `X^{|H|}` aliases `1` on `H` and forges arbitrary subgroup sums (`degree_overflow_sumcheck_forgery_witness`).
   - **Our Solution**: Pairing our explicit degree-overflow forgery witness with exact low-degree decomposition (`aurora_univariate_sumcheck_decomp`, `aurora_sumcheck_recover_mean`) formally isolates why FRI must enforce strict `< |H| - 1` degree bounds on `g`.
2. **Coset Disjointness for Division-Free Quotient Evaluation ([`UnivariateRowcheck.lean`](VerifiedAurora/UnivariateRowcheck.lean))**:
   - **Open Problem During Verification**: Evaluating the R1CS rowcheck quotient `(A z · B z - C z) / Z_H` on an LDE domain collides with `0 / 0` if the evaluation coset intersects `H`.
   - **Our Solution**: We prove non-vanishing unit invertibility of `Z_H` across shifted multiplicative cosets (`rowcheck_shifted_coset_nonzero`).
3. **Batch FRI Combination Over Non-Domain Rings ([`AuroraSoundnessExtractor.lean`](VerifiedAurora/AuroraSoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Random linear batching of multiple oracle claims fails when challenge differences hit zero divisors (`nonunit_batch_obstruction`).
   - **Our Solution**: We prove division-free 3-query Vandermonde extraction (`aurora_three_query_batch_extract`) over general commutative rings.

## Scope

This repository mechanizes the multiplicative-subgroup univariate sumcheck, matrix-transpose lincheck, Hadamard rowcheck, and Vandermonde batching extractors of Aurora. Reed–Solomon FRI proximity gaps remain covered in separate RS IOP literature outside this formalization.

## Axiom Audit

[`VerifiedAurora/Audit/Axioms.lean`](VerifiedAurora/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedAurora/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_aurora,
  author       = {Xu, Hao},
  title        = {{Verified Aurora}: A {Lean~4} Formalization of Multiplicative-Coset Univariate Sumcheck, Lincheck, and Rowcheck for {Aurora}},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-aurora}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Aurora: Transparent Succinct Arguments for R1CS* by Eli Ben-Sasson, Alessandro Chiesa, Michael Riabzev, Nicholas Spooner, Madars Virza, and Nicholas P. Ward (EUROCRYPT 2019, LNCS 11476, pp. 103–128 / [IACR ePrint 2018/828](https://eprint.iacr.org/2018/828)). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
