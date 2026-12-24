import Common.Regularity.Proof.Ring
import Shared.Circuit.Base1
namespace Rime.Counted.Library.Named
open Polynomial
open Common (q Fq)
theorem prime_q : q.Prime := by norm_num [q]
instance : Fact q.Prime := ⟨prime_q⟩
theorem no_root5 (b : Fq) : b ^ 2 ≠ 5 ∧ b ^ 2 ≠ -5 := by
  have key (a : Fq) (ha : a ≠ 0) (h1 : a ^ 4190208 ≠ 1) : b ^ 2 ≠ a := fun h => by
    have hb : b ≠ 0 := fun e => ha (by rw [← h, e, zero_pow two_ne_zero])
    exact h1 (by rw [← h, ← pow_mul]; exact ZMod.pow_card_sub_one_eq_one hb)
  refine ⟨key 5 (by decide : (5 : ZMod 8380417) ≠ 0) ?_, key (-5) (by decide : (-5 : ZMod 8380417) ≠ 0) ?_⟩
  · show ¬ (5 : ZMod 8380417) ^ 4190208 = 1
    reduce_mod_char; decide
  · rw [Even.neg_pow ⟨2095104, rfl⟩]
    show ¬ (5 : ZMod 8380417) ^ 4190208 = 1
    reduce_mod_char; decide
theorem no_sqrt (m : ℕ) (hm : Even m) (hm0 : m ≠ 0) (E : Type) [Field E] [Algebra Fq E] (x : E)
    (hx : minpoly Fq x = X ^ m - C 5) : Irreducible (X ^ 2 - C (IntermediateField.AdjoinSimple.gen Fq x)) := by
  have hi : IsIntegral Fq x := not_not.mp fun h => by
    simpa only [degree_zero, degree_X_pow_sub_C (Nat.pos_of_ne_zero hm0), WithBot.natCast_ne_bot] using
      congr_arg degree (hx.symm.trans (dif_neg h))
  refine X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => (no_root5 (Algebra.norm Fq b)).2 ?_
  rw [← map_pow, hb, ← IntermediateField.adjoin.powerBasis_gen hi, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly]
  simp [IntermediateField.minpoly_gen, hx, hm.neg_one_pow]
  exact fun h => hm0 h.symm
theorem five_irreducible : Irreducible (X ^ 8 - C 5 : Fq[X]) := by
  have h2 : Irreducible (X ^ 2 - C 5 : Fq[X]) := X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b => (no_root5 b).1
  have h4 : Irreducible (X ^ (2 * 2) - C 5 : Fq[X]) := X_pow_mul_sub_C_irreducible h2 (no_sqrt 2 even_two two_ne_zero)
  exact X_pow_mul_sub_C_irreducible (n := 2) h4 (no_sqrt 4 ⟨2, rfl⟩ four_ne_zero)
end Rime.Counted.Library.Named
