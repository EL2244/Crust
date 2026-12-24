import MoulinMajority.Model.CheckField
/-! # Z^16 - 5 is irreducible mod q -/
namespace MoulinMajority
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
theorem five_irreducible : Irreducible (X ^ 16 - C 5 : Fq[X]) := Check.two_pow_irreducible no_root5 3
end MoulinMajority
