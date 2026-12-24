import Refine.RimeEarned.Proof.Fixed
/-! # The small calls of round.rs -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar rime_earned rime_earned.capped RimeCapped Fips204 Finset ControlFlow
set_option linter.unusedSectionVars false
namespace Fx

theorem below_spec (a b : U64) (ha : a.val < 2 ^ 63) (hb : b.val < 2 ^ 63) : round.below a b ⦃ r => r.val = if a.val < b.val then 1 else 0 ⦄ := by
  unfold round.below
  simp only [lift, bind_tc_ok]
  refine spec_mono (shr64 _ _ 63 rfl (by omega)) fun r h => ?_
  rw [h, wsub64]; split <;> omega
theorem equal_spec (a b : U64) (ha : a.val < 2 ^ 63) (hb : b.val < 2 ^ 63) : round.equal a b ⦃ r => r.val = if a.val = b.val then 1 else 0 ⦄ := by
  unfold round.equal
  simp only [lift, bind_tc_ok]
  refine spec_mono (shr64 _ _ 63 rfl (by omega)) fun r h => ?_
  have l := Nat.xor_lt_two_pow ha hb
  have z : a.val ^^^ b.val = 0 ↔ a.val = b.val := Nat.xor_eq_zero_iff
  have o : (1#u64).val = 1 := rfl
  rw [h, wsub64, UScalar.val_xor, o]; split <;> omega
theorem pick_spec (bit a b : U64) (c : Prop) [Decidable c] (h : bit.val = if c then 1 else 0) :
    round.pick bit a b ⦃ r => r.val = if c then a.val else b.val ⦄ := by
  unfold round.pick
  refine spec_bind (mask_spec _ c h) fun m hm => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (choose_spec _ _ _ hm) fun r hr => (spec_ok _).2 ?_
  have := lt64 a; have := lt64 b
  rw [c64, hr]; split <;> rw [up] <;> omega
theorem hcastU (x : I64) : ((IScalar.hcast .U64 x).val : ℤ) = x.val % 2 ^ 64 := by
  rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]; rfl
theorem bmod64 {x v : ℤ} (h : x % 2 ^ 64 = v % 2 ^ 64) (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) : x.bmod (2 ^ 64) = v := by
  simp only [Int.bmod]; push_cast; split <;> omega
theorem bmod32 {x v : ℤ} (h : x % 2 ^ 32 = v % 2 ^ 32) (hv : -2 ^ 31 ≤ v ∧ v < 2 ^ 31) : x.bmod (2 ^ 32) = v := by
  simp only [Int.bmod]; push_cast; split <;> omega
theorem hcastI (u : U64) {v : ℤ} (h : (u.val : ℤ) % 2 ^ 64 = v % 2 ^ 64) (hv : -2 ^ 63 ≤ v ∧ v < 2 ^ 63) :
    (UScalar.hcast .I64 u).val = v := by rw [UScalar.hcast_val_eq]; exact bmod64 h hv
theorem size_spec (x : I64) (hx : -2 ^ 63 < x.val) :
    round.size x ⦃ a n => a.val = x.val.natAbs ∧ n.val = if x.val < 0 then 1 else 0 ⦄ := by
  unfold round.size
  have hb : x.val < 2 ^ 63 := x.hBounds.2
  step as ⟨s, hs⟩
  replace hs : s.val = if x.val < 0 then -1 else 0 := hs.trans (shr_sign x (k := 63) rfl)
  simp only [lift, bind_tc_ok]
  have a := hcastU (core.num.I64.wrapping_sub (x ^^^ s) s)
  have b := hcastU (s &&& 1#i64)
  have o : (1#i64).val = 1 := rfl
  rw [(sign_and hs _).1, o] at b
  rw [core.num.I64.wrapping_sub_val_eq, sign_xor hs, hs, bmod64 (v := |x.val|) (by split <;> [rw [abs_of_neg ‹_›]; rw [abs_of_nonneg (by omega)]] <;> congr 1 <;> omega)
    (by rw [Int.abs_eq_natAbs]; omega), Int.abs_eq_natAbs] at a
  refine (spec_ok _).2 ⟨by omega, ?_⟩
  split at b <;> simp only [*, if_true, if_false] <;> omega
theorem scale_spec (y : round.Grid) (Γ : Grid) (hk : y.kap.val = Γ.KAP) (hs : y.shift.val = Γ.sh) (h64 : Γ.sh ≤ 64) (x : U64)
    (h : Γ.scale x.val < 2 ^ 128) : round.Grid.scale y x ⦃ r => r.val = Γ.scale x.val ⦄ := by
  unfold round.Grid.scale
  have hx := lt64 x; have hK := lt128 y.kap
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr _ _ 64 rfl (by omega)) fun i1 e1 => ?_
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  have l1 := mul_lt (a := x.val) (b := i1.val) hx (by omega)
  have l2 := mul_lt (a := x.val) (b := y.kap.val % 2 ^ 64) hx (by omega)
  rw [wmul, up, Nat.mod_eq_of_lt (a := x.val * i1.val) (by omega), Nat.shiftLeft_eq, e4, hs] at e5
  rw [wmul, up, low, Nat.mod_eq_of_lt (a := x.val * _) (by omega), Nat.shiftRight_eq_div_pow, hs] at e6
  have e : Γ.scale x.val = x.val * i1.val * 2 ^ (64 - Γ.sh) + x.val * (y.kap.val % 2 ^ 64) / 2 ^ Γ.sh := by
    have p : 2 ^ 64 = 2 ^ (64 - Γ.sh) * 2 ^ Γ.sh := by rw [← pow_add]; congr 1; omega
    have k : y.kap.val = i1.val * 2 ^ 64 + y.kap.val % 2 ^ 64 := by omega
    rw [Grid.scale, ← hk, Nat.shiftRight_eq_div_pow, Nat.add_comm, ← Nat.add_mul_div_right _ _ (by positivity)]
    congr 1
    conv_lhs => rw [k]
    rw [Nat.mul_assoc (x.val * i1.val), ← p]; ring
  have sz : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  rw [wadd, e5, e6, sz, Nat.mod_add_mod, ← e, Nat.mod_eq_of_lt h]
theorem scale_mono (Γ : Grid) {a b : ℕ} (h : a ≤ b) : Γ.scale a ≤ Γ.scale b := by
  simp only [Grid.scale, Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)
theorem signed_spec (y : round.Grid) (Γ : Grid) (hk : y.kap.val = Γ.KAP) (hs : y.shift.val = Γ.sh) (h64 : Γ.sh ≤ 64) (x : I64) (r s : U32)
    (n : Usize) (hx : -2 ^ 63 < x.val) (h : Γ.scale x.val.natAbs < 2 ^ 128) (hr : r.val < 128) (h' : Γ.scale x.val.natAbs >>> r.val ≤ 2 ^ 126)
    (hn : n.val ≤ 7) (hu : (exp (Γ.scale x.val.natAbs >>> r.val) s.val n.val).1 < 2 ^ 128) :
    round.Grid.signed y x r s n ⦃ p m => (p.val, m.val) = Γ.signed x.val r.val s.val n.val ⦄ := by
  unfold round.Grid.signed
  refine spec_bind (size_spec x hx) fun ⟨a, neg⟩ ⟨ha, hneg⟩ => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (scale_spec y Γ hk hs h64 a (ha ▸ h)) fun i hi => ?_
  step as ⟨i1, h1⟩
  rw [hi, ha] at h1
  refine spec_bind (exp_both_spec i1 s n (h1 ▸ h') hn (h1 ▸ hu)) fun ⟨u, d⟩ ⟨e1, e2⟩ => ?_
  refine spec_bind (mask_spec _ _ hneg) fun m hm => ?_
  refine (spec_ok _).2 ?_
  show ((u ^^^ _).val, (d ^^^ _).val) = _
  rw [UScalar.val_xor, UScalar.val_xor, hm.and_left, UScalar.val_xor, Grid.signed, ← h1]
  split
  · rw [Nat.xor_xor_cancel_left, Nat.xor_comm u.val, Nat.xor_xor_cancel_left, e1, e2]; rfl
  · rw [Nat.xor_zero, Nat.xor_zero, e1, e2]
/-- Both values of Signed lie under the first value of Exp at a larger argument. -/
theorem signed_le (Γ : Grid) (X : ℤ) (r s n : ℕ) {b : ℕ} (h : X.natAbs ≤ b) (hb : Γ.scale b >>> r ≤ 2 ^ 126) :
    Γ.scale X.natAbs >>> r ≤ 2 ^ 126 ∧ (exp (Γ.scale X.natAbs >>> r) s n).1 ≤ (exp (Γ.scale b >>> r) s n).1 ∧
    (Γ.signed X r s n).1 ≤ (exp (Γ.scale b >>> r) s n).1 ∧ (Γ.signed X r s n).2 ≤ (exp (Γ.scale b >>> r) s n).1 := by
  have a : Γ.scale X.natAbs >>> r ≤ Γ.scale b >>> r := by
    simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right (scale_mono Γ h)
  have u := exp_up_mono a s n
  have d := (exp_down_le (a.trans hb) s n).trans (exp_up_ge hb s n)
  refine ⟨a.trans hb, u, ?_⟩
  unfold Grid.signed; dsimp only; split
  · exact ⟨d, u⟩
  · exact ⟨u, d⟩
theorem power_over_spec (d : U64) (h : 2 ^ 13 < d.val) : round.power_over d ⦃ r => r.val = 2 ^ 141 / d.val ⦄ := by
  unfold round.power_over
  have hd := lt64 d
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl _ _ 77 rfl (by omega)) fun top ht => ?_
  replace ht : top.val = 2 ^ 77 := ht
  refine spec_bind (U128.div_spec _ (by rw [up]; omega)) fun i hi => ?_
  refine spec_bind (shl _ _ 64 rfl (by omega)) fun i1 h1 => ?_
  refine spec_bind (U128.rem_spec _ (by rw [up]; omega)) fun i2 h2 => ?_
  refine spec_bind (shl _ _ 64 rfl (by omega)) fun i3 h3 => ?_
  refine spec_bind (U128.div_spec _ (by rw [up]; omega)) fun i4 h4 => ?_
  rw [up, ht] at hi h2; rw [up] at h4
  have a : i.val < 2 ^ 64 := by rw [hi, Nat.div_lt_iff_lt_mul (by omega)]; omega
  have b : i2.val < d.val := by rw [h2]; exact Nat.mod_lt _ (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at h1 h3
  have c : i4.val < 2 ^ 64 := by rw [h4, h3, Nat.div_lt_iff_lt_mul (by omega)]; omega
  refine spec_mono (U128.add_spec (by simp [U128.max, U128.numBits]; omega)) fun r hr => ?_
  have e : 2 ^ 141 = i2.val * 2 ^ 64 + i.val * 2 ^ 64 * d.val := by
    have := Nat.div_add_mod (2 ^ 77) d.val
    rw [← hi, ← h2] at this
    rw [Nat.mul_right_comm, ← Nat.add_mul, Nat.add_comm, Nat.mul_comm i.val, this, ← pow_add]
  rw [hr, h1, h4, h3, e, Nat.add_mul_div_right _ _ (by omega), Nat.add_comm]
theorem div_inverse {A D : ℕ} (hD : 0 < D) (h : A * D < 2 ^ 70) : A * (2 ^ 70 / D + 1) / 2 ^ 70 = A / D := by
  have a := Nat.div_add_mod (2 ^ 70) D; have a' := Nat.mod_lt (2 ^ 70) hD
  have b := Nat.div_add_mod A D; have b' := Nat.mod_lt A hD
  generalize 2 ^ 70 / D = I at *; generalize 2 ^ 70 % D = r at *; generalize A / D = u at *; generalize A % D = v at *
  generalize 2 ^ 70 = M at *
  subst a b
  refine Nat.div_eq_of_lt_le (by nlinarith [Nat.zero_le (v * (I + 1)), Nat.mul_le_mul_left u a'.le]) ?_
  refine Nat.lt_of_mul_lt_mul_left (a := D) ?_
  nlinarith [Nat.mul_le_mul_right (D * I + r) (Nat.succ_le_of_lt b'), Nat.zero_le ((D * u + v) * r)]
end Fx
open Fx
theorem Fx.round_point (k : I32) (step points : U32) (hp : 0 < points.val ∧ points.val ≤ 2 ^ 12) (hs : step.val ≤ 2 ^ 16) :
    round.point k step points ⦃ r => -(points.val : ℤ) ≤ k.val → k.val < 2 * points.val → r.val = k.val * step.val + k.val / points.val ⦄ := by
  unfold round.point
  have a : (UScalar.hcast .I32 points).val = points.val := by rw [UScalar.hcast_val_eq]; exact bmod32 rfl (by omega)
  have b : (UScalar.hcast .I32 step).val = step.val := by rw [UScalar.hcast_val_eq]; exact bmod32 rfl (by omega)
  simp only [lift, bind_tc_ok]
  step as ⟨i1, h1⟩
  step as ⟨o, ho⟩
  step as ⟨i5, h5⟩
  intro lo hi
  replace ho := ho.trans (shr_sign _ (k := 31) rfl)
  replace h5 := h5.trans (shr_sign _ (k := 31) rfl)
  rw [core.num.I32.wrapping_sub_val_eq, h1, a, bmod32 rfl (by omega)] at ho
  have m : |k.val * step.val| ≤ 2 ^ 13 * 2 ^ 16 := by
    rw [abs_mul]; exact mul_le_mul (abs_le.2 ⟨by omega, by omega⟩) (abs_le.2 ⟨by omega, by omega⟩) (abs_nonneg _) (by norm_num)
  have m := abs_le.1 m
  have d : k.val / points.val = (if k.val < 0 then -1 else 0) - if (points.val : ℤ) - 1 - k.val < 0 then -1 else 0 := by
    have hp' : (0 : ℤ) < points.val := by omega
    refine (Int.ediv_eq_iff_of_pos hp').2 ?_
    split <;> split <;> omega
  rw [core.num.I32.wrapping_sub_val_eq, core.num.I32.wrapping_add_val_eq, core.num.I32.wrapping_mul_val_eq, b, ho, h5, d,
    bmod32 (x := k.val * _) rfl (by omega), bmod32 (x := k.val * _ + _) rfl (by split <;> omega),
    bmod32 rfl (by split <;> split <;> omega)]
  ring
end Refine.RimeEarned
