import Mathlib.FieldTheory.KummerExtension
import Refine.StatelessKeygen.Statement.Extension
/-! # Z^16 - 10 is irreducible over F_q -/
noncomputable section
namespace Refine.StatelessKeygen
open Polynomial Common IntermediateField AdjoinRoot

theorem ten_pow : (10 : Fq) ^ 4190208 = 8380416 := by
  show (10 : ZMod 8380417) ^ 4190208 = 8380416
  reduce_mod_char
theorem root_neg : (4808194 : Fq) ^ 2 = -1 := by
  show (4808194 : ZMod 8380417) ^ 2 = -1
  reduce_mod_char
theorem ten_no_square (b : Fq) : b ^ 2 ≠ 10 := fun h => by
  have ne {a c : ℕ} (g : a % q ≠ c % q) : (a : Fq) ≠ c := fun e => g ((ZMod.natCast_eq_natCast_iff' _ _ _).1 e)
  have b0 : b ≠ 0 := by
    rintro rfl
    rw [zero_pow (by norm_num)] at h
    exact ne (a := 0) (c := 10) (by norm_num [q]) (by exact_mod_cast h)
  have := ZMod.pow_card_sub_one_eq_one b0
  rw [show q - 1 = 2 * 4190208 by norm_num [q], pow_mul, h, ten_pow] at this
  exact ne (a := 8380416) (c := 1) (by norm_num [q]) (by exact_mod_cast this)
theorem binomial_irreducible : ∀ k : ℕ, Irreducible (X ^ (2 ^ (k + 1)) - C 10 : Fq[X])
  | 0 => X_pow_sub_C_irreducible_of_prime Nat.prime_two ten_no_square
  | k + 1 => by
    rw [pow_succ']
    refine X_pow_mul_sub_C_irreducible (binomial_irreducible k) fun E _ _ x hx => ?_
    have hx' : IsIntegral Fq x := by
      by_contra h
      rw [minpoly.eq_zero h] at hx
      exact (binomial_irreducible k).ne_zero hx.symm
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => ?_
    refine ten_no_square (4808194 * Algebra.norm Fq b) ?_
    rw [mul_pow, root_neg, ← map_pow, hb, ← adjoin.powerBasis_gen hx', Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
    simp [minpoly_gen, hx, adjoin.powerBasis_dim, pow_succ]
theorem modulus_irreducible : Irreducible modulus := binomial_irreducible 3
theorem isExtension : IsExtension := by
  haveI : Fact (Irreducible modulus) := ⟨modulus_irreducible⟩
  haveI : Module.Finite Fq K := (AdjoinRoot.powerBasis' modulus_monic).finite
  refine ⟨Field.toIsField _, ?_⟩
  rw [Module.natCard_eq_pow_finrank (K := Fq), Nat.card_zmod, (AdjoinRoot.powerBasis' modulus_monic).finrank,
    AdjoinRoot.powerBasis'_dim, modulus_degree]

end Refine.StatelessKeygen
