import Refine.RimeEarned.Proof.Fixed.Words
/-! # Fixed point, and Accept -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar rime_earned rime_earned.capped RimeCapped Fips204 Finset ControlFlow
set_option linter.unusedSectionVars false
open Fx
variable [rime_earned.Ext]

@[step] theorem coin_spec (b : Slice U8) (i : Usize) (h : i.val + 12 ≤ b.length) :
    fixed.coin b i ⦃ r => r.val = num (bytes b.val) i.val 12 ∧ r.val < 2 ^ 96 ⦄ := by
  unfold fixed.coin
  have hb := b.property
  step as ⟨s, back, hs, hl, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, hl1⟩
  step as ⟨s2, h2⟩
  have e : bytes (back s2).val = part (bytes b.val) i.val 12 ++ List.replicate 4 0 := by
    have l1 : s1.val.length = 12 := by have : s1.length = s1.val.length := rfl; omega
    rw [hback, h2, List.setSlice!, l1, h1, hj]
    simp [List.slice, part, bytes_take, bytes_drop, List.take_take]
    rfl
  have hp : (part (bytes b.val) i.val 12).length = 12 := by simp [part]; simp at h; omega
  have := number_lt (part (bytes b.val) i.val 12)
  rw [hp] at this
  rw [u128_from_le, e, number_zeros]
  exact ⟨rfl, this.trans_le (by norm_num)⟩
theorem Fx.chance_spec (e : U128) (he : e.val < 2 ^ 87) :
    test.chance e ⦃ r => r.val = (exp (2 ^ 35 * e.val) 11 7).2 >>> 31 - 2 ^ 24 ⦄ := by
  unfold test.chance
  refine spec_bind (shl _ _ 35 rfl (by omega)) fun i hi => ?_
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm] at hi
  refine spec_bind (exp_down_spec _ _ _ (by omega) (by simp)) fun d hd => ?_
  have hd' := exp_down_le (x := i.val) (by omega) 11 7
  replace hd : d.val = (exp i.val 11 7).2 := hd
  rw [← hi, ← hd, Nat.shiftRight_eq_div_pow]; rw [← hd] at hd'
  refine spec_bind (shr _ _ 31 rfl (by omega)) fun i2 h2 => ?_
  refine spec_bind (shl _ _ 24 rfl (by omega)) fun i3 h3 => ?_
  replace h3 : i3.val = 2 ^ 24 := h3
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr _ _ 127 rfl (by omega)) fun i4 h4 => ?_
  rw [wsub] at h4
  simp only [ONE] at hd'
  refine spec_bind (mask_spec _ (2 ^ 24 ≤ i2.val) ?_) fun m hm => (spec_ok _).2 ?_
  · rw [UScalar.val_xor, c64]
    split
    · rw [show i4.val = 0 by omega]; rfl
    · rw [show i4.val = 1 by omega]; rfl
  · rw [hm.and_right, wsub]; split <;> omega
theorem Fx.hcast128 (x : I128) : ((IScalar.hcast .U128 x).val : ℤ) = x.val % 2 ^ 128 := by
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; rfl
/-- The top bit of a difference is its sign. -/
theorem Fx.sign_bit (x y : I128) (h : |x.val - y.val| < 2 ^ 127) :
    (IScalar.hcast .U128 (core.num.I128.wrapping_sub x y)).val / 2 ^ 127 = if x.val < y.val then 1 else 0 := by
  have e := hcast128 (core.num.I128.wrapping_sub x y)
  have := abs_lt.1 h
  rw [core.num.I128.wrapping_sub_val_eq, Int.bmod_eq_of_le (by omega) (by omega)] at e
  split <;> omega
theorem accept_spec (e : I128) (b : Slice U8) (hb : b.length = 12) (he : |e.val| < 2 ^ 120) :
    test.accept e b ⦃ r => (r = true ↔ Accepts e.val (number (bytes b.val))) ⦄ := by
  unfold test.accept
  have he' := abs_lt.1 he
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr _ _ 127 rfl (by omega)) fun i2 h2 => ?_
  rw [sign_bit _ _ (by rw [abs_lt]; simp; omega)] at h2
  step as ⟨i3, h3⟩
  replace h3 : i3.val = 2 ^ 87 := by rw [h3]; simp [I128.size, I128.numBits]; decide
  refine spec_bind (shr _ _ 127 rfl (by omega)) fun i6 h6 => ?_
  rw [sign_bit _ _ (by rw [abs_lt]; omega), h3] at h6
  have hs : (UScalar.cast .U64 i2).val = if e.val ≤ 0 then 1 else 0 := by
    have : (1#i128).val = 1 := rfl
    rw [c64, h2]; split <;> split <;> omega
  generalize UScalar.cast .U64 i2 = sure at hs ⊢
  have hin : (UScalar.cast .U64 i6 &&& ~~~sure).val = if 0 < e.val ∧ e.val < 2 ^ 87 then 1 else 0 := by
    have n : (~~~sure).val = 2 ^ 64 - 1 - sure.val := by
      show (~~~sure.bv).toNat = _; rw [BitVec.toNat_not]; rfl
    rw [UScalar.val_and, n, hs, c64, h6]
    by_cases c : e.val ≤ 0 <;> by_cases c' : e.val < 2 ^ 87
    · rw [if_pos c, if_pos c', if_neg (by omega)]; decide
    · omega
    · rw [if_neg c, if_pos c', if_pos (by omega)]; decide
    · rw [if_neg c, if_neg c', if_neg (by omega)]; decide
  refine spec_bind (mask_spec _ _ hin) fun m hm => ?_
  have hv := hm.and_right (IScalar.hcast .U128 e)
  have hc := hcast128 e
  refine spec_bind (chance_spec _ (by rw [hv]; split <;> omega)) fun ch hch => ?_
  refine spec_bind (mask_spec _ _ hin) fun m' hm' => ?_
  refine spec_bind (coin_spec b _ (by simp [hb])) fun u ⟨hu, hu'⟩ => ?_
  have hn : num (bytes b.val) (0#usize).val 12 = number (bytes b.val) := by
    simp only [num, part]; rw [List.take_of_length_le (by simp at hb ⊢; omega)]; rfl
  rw [hn] at hu
  refine spec_bind (shr _ _ 127 rfl (by omega)) fun i16 h16 => (spec_ok _).2 ?_
  have ht := hm'.and_right ch
  have hl : ch.val < 2 ^ 97 := by
    have := exp_down_le (x := 2 ^ 35 * (IScalar.hcast .U128 e &&& m).val) (by rw [hv]; split <;> omega) 11 7
    rw [hch, Nat.shiftRight_eq_div_pow]; simp only [ONE] at this; omega
  rw [wsub] at h16
  have h17 : (UScalar.cast .U64 i16).val = if u.val < (ch &&& m').val then 1 else 0 := by
    rw [c64]; have : (ch &&& m').val < 2 ^ 97 := by rw [ht]; split <;> omega
    split <;> omega
  rw [decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_or, hs, h17, ht, ← hu, Accepts]
  by_cases c : e.val ≤ 0
  · rw [if_pos c, if_neg (show ¬ (0 < e.val ∧ _) by omega), if_neg (Nat.not_lt_zero _)]
    exact ⟨fun _ => .inl c, fun _ => rfl⟩
  · by_cases c' : e.val < 2 ^ 87
    · rw [if_pos (by omega)] at hv
      rw [if_neg c, if_pos (show 0 < e.val ∧ _ by omega), hch, hv, show (IScalar.hcast .U128 e).val = e.val.toNat by omega]
      split
      · next h => exact ⟨fun _ => .inr ⟨c', h⟩, fun _ => rfl⟩
      · next h => exact ⟨fun x => absurd x (by decide), fun x => x.elim (absurd · c) (absurd ·.2 h)⟩
    · rw [if_neg c, if_neg (show ¬ (0 < e.val ∧ _) by omega), if_neg (Nat.not_lt_zero _)]
      exact ⟨fun x => absurd x (by decide), fun x => x.elim (absurd · c) (absurd ·.1 c')⟩
end Refine.RimeEarned
