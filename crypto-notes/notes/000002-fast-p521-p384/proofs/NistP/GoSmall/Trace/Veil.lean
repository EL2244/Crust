import NistP.GoSmall.Trace.Ideal
/-! # A number is known from its limbs -/
namespace NistP.GoSmall.Trace
set_option exponentiation.threshold 600

theorem val_mod : ∀ (x y : List Isa.W), x.length = y.length → Words.val 64 x = Words.val 64 y → x = y
  | [], [], _, _ => rfl
  | a :: x, b :: y, l, e => by
    have := a.isLt; have := b.isLt
    simp only [Words.val] at e
    rw [BitVec.eq_of_toNat_eq (show a.toNat = b.toNat by omega), val_mod x y (by simpa using l) (by omega)]
theorem veiled_inj : Set.InjOn Words.veiled (Set.Iio (2 ^ 540)) := fun a ha b hb e => by
  have e := val_mod _ _ (by simp [Words.veilWords]) e
  have d (i) (hi : i < 9) : a / 2 ^ (60 * i) % 2 ^ 60 = b / 2 ^ (60 * i) % 2 ^ 60 := by
    have := congrArg (·[i]?) e
    simp only [Words.veilWords, List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq, BitVec.xor_left_inj] at this
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this; omega
  refine Nat.eq_of_testBit_eq fun p => ?_
  by_cases hp : p < 540
  · have := congrArg (·.testBit (p % 60)) (d (p / 60) (by omega))
    simpa only [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, decide_eq_true (Nat.mod_lt p (by decide : 60 > 0)), Bool.true_and, Nat.mod_add_div] using this
  · have big : 2 ^ 540 ≤ 2 ^ p := Nat.pow_le_pow_right two_pos (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ha big), Nat.testBit_lt_two_pow (lt_of_lt_of_le hb big)]
theorem unveil {a} (h : a < 2 ^ 540) : Function.invFunOn Words.veiled (Set.Iio (2 ^ 540)) (Words.veiled a) = a := veiled_inj.leftInvOn_invFunOn h

end NistP.GoSmall.Trace
