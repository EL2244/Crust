import Refine.Ogive.Proof.Nonce.Math
/-! # The calls of fixed.rs -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar ogive Finset ControlFlow
set_option linter.unusedSectionVars false

namespace Fx
theorem lt128 (x : U128) : x.val < 2 ^ 128 := x.hBounds
theorem lt64 (x : U64) : x.val < 2 ^ 64 := x.hBounds
theorem c64 (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
theorem up (x : U64) : (core.convert.num.FromU128U64.from x).val = x.val := core.convert.num.FromU128U64.from_val_eq x
theorem wadd (x y : U128) : (core.num.U128.wrapping_add x y).val = (x.val + y.val) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_add_val_eq, size_eq]; rfl
theorem wsub (x y : U128) : (core.num.U128.wrapping_sub x y).val = (x.val + (2 ^ 128 - y.val)) % 2 ^ 128 := by
  rw [core.num.U128.wrapping_sub_val_eq, size_eq]; rfl
theorem wmul (x y : U128) : (core.num.U128.wrapping_mul x y).val = x.val * y.val % 2 ^ 128 := by
  rw [core.num.U128.wrapping_mul_val_eq, size_eq]; rfl
theorem wadd64 (x y : U64) : (core.num.U64.wrapping_add x y).val = (x.val + y.val) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_add_val_eq, size_eq]; rfl
theorem wsub64 (x y : U64) : (core.num.U64.wrapping_sub x y).val = (x.val + (2 ^ 64 - y.val)) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_sub_val_eq, size_eq]; rfl
theorem wmul64 (x y : U64) : (core.num.U64.wrapping_mul x y).val = x.val * y.val % 2 ^ 64 := by
  rw [core.num.U64.wrapping_mul_val_eq, size_eq]; rfl
theorem low (x : U128) : (x &&& 18446744073709551615#u128).val = x.val % 2 ^ 64 := and_low (k := 64) rfl
theorem shr (x : U128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : x >>> k ⦃ z => z.val = x.val / 2 ^ n ⦄ :=
  spec_mono (U128.ShiftRight_IScalar_spec x k (by omega) (by omega)) fun z h => by
    rw [h.1, Nat.shiftRight_eq_div_pow, show IScalar.toNat k = n by simp [IScalar.toNat, hk]]
theorem shl (x : U128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : x <<< k ⦃ z => z.val = x.val * 2 ^ n % 2 ^ 128 ⦄ :=
  spec_mono (U128.ShiftLeft_IScalar_spec x k (by omega) (by omega)) fun z h => by
    rw [h.1, Nat.shiftLeft_eq, show IScalar.toNat k = n by simp [IScalar.toNat, hk]]; simp [U128.size, U128.numBits]
theorem shr64 (x : U64) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 64) : x >>> k ⦃ z => z.val = x.val / 2 ^ n ⦄ :=
  spec_mono (U64.ShiftRight_IScalar_spec x k (by omega) (by omega)) fun z h => by
    rw [h.1, Nat.shiftRight_eq_div_pow, show IScalar.toNat k = n by simp [IScalar.toNat, hk]]
theorem shl64 (x : U64) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 64) : x <<< k ⦃ z => z.val = x.val * 2 ^ n % 2 ^ 64 ⦄ :=
  spec_mono (U64.ShiftLeft_IScalar_spec x k (by omega) (by omega)) fun z h => by
    rw [h.1, Nat.shiftLeft_eq, show IScalar.toNat k = n by simp [IScalar.toNat, hk]]; simp [U64.size, U64.numBits]
theorem mul_lt {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : a * b ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
  Nat.mul_le_mul (by omega) (by omega)

theorem fixed_mul_spec (a b : U128) (h : mul a.val b.val < 2 ^ 128) : fixed.mul a b ⦃ r => r.val = mul a.val b.val ⦄ := by
  unfold fixed.mul
  have ha := lt128 a; have hb := lt128 b
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr _ _ 64 rfl (by omega)) fun a1 e1 => ?_
  refine spec_bind (shr _ _ 64 rfl (by omega)) fun b1 e2 => ?_
  refine spec_bind (shl _ _ 1 rfl (by omega)) fun i1 e3 => ?_
  refine spec_bind (shr _ _ 63 rfl (by omega)) fun i3 e4 => ?_
  refine spec_bind (shr _ _ 63 rfl (by omega)) fun i6 e5 => ?_
  rw [wmul] at e3 e4 e5
  rw [low] at e4 e5
  have l01 := mul_lt (a := a.val % 2 ^ 64) (b := b1.val) (by omega) (by omega)
  have l10 := mul_lt (a := a1.val) (b := b.val % 2 ^ 64) (by omega) (by omega)
  have l11 := mul_lt (a := a1.val) (b := b1.val) (by omega) (by omega)
  unfold mul at h ⊢
  simp only [Nat.shiftRight_eq_div_pow, ← e1, ← e2, Nat.mul_assoc] at h ⊢
  simp only [spec_ok, wadd, e3, e4, e5]
  omega
theorem one_spec : fixed.ONE ⦃ r => r.val = ONE ⦄ := by
  unfold fixed.ONE
  exact spec_mono (shl _ _ 127 rfl (by omega)) fun r h => h.trans (by decide)
theorem inverse_spec : fixed.INVERSE ⦃ a => ∀ k < 16, (a.val[k]!).val = INV k ⦄ := by
  unfold fixed.INVERSE fixed.inverses
  refine spec_bind one_spec fun o ho => ?_
  unfold fixed.inverses_loop
  refine loop.spec_decr_nat (fun x => 16 - x.2.1.val) (fun x => 1 ≤ x.2.1.val ∧ x.2.1.val ≤ 16 ∧ x.2.2.val = (x.2.1.val - 1).factorial ∧
    ∀ k < x.2.1.val, (x.1.val[k]!).val = INV k) _ _ _ ?_ ⟨by simp, by simp, by simp, ?_⟩
  · rintro ⟨out, k, f⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [fixed.inverses_loop.body]
    split
    · next hk =>
      have hk : k.val < 16 := hk
      have hc : (UScalar.cast .U128 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)
      have hf : f.val * k.val = k.val.factorial := by
        rw [h3]; conv_rhs => rw [show k.val = k.val - 1 + 1 by omega, Nat.factorial_succ]
        rw [Nat.mul_comm, show k.val - 1 + 1 = k.val by omega]
      have hl : k.val.factorial ≤ (16 : ℕ).factorial := Nat.factorial_le hk.le
      have hp := k.val.factorial_pos
      have : (16 : ℕ).factorial < 2 ^ 64 := by decide
      simp only [lift, bind_tc_ok]
      refine spec_bind (U128.mul_spec (by rw [hc, hf]; simp [U128.max, U128.numBits]; omega)) fun f1 e1 => ?_
      rw [hc, hf] at e1
      refine spec_bind one_spec fun o1 ho1 => ?_
      refine spec_bind (U128.div_spec _ (by omega)) fun i2 e2 => ?_
      step as ⟨a, ea⟩
      step as ⟨k1, ek⟩
      refine ⟨by omega, by omega, by rw [e1, ek]; rfl, fun j hj => ?_, by omega⟩
      have hl : k.val < out.val.length := by rw [out.property]; exact hk
      by_cases c : j = k.val
      · subst c; simp [ea, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hl, e2, ho1, e1, INV]
      · have := h4 j (by omega)
        simpa [ea, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using this
    · next hk =>
      have hk : ¬ k.val < 16 := hk
      exact (spec_ok _).2 fun j hj => h4 j (by omega)
  · intro k hk
    have : k = 0 := by simp at hk; omega
    subst this
    simp [ho, inv_zero]
theorem inv_at {a : Array U128 16#usize} (h : ∀ k < 16, (a.val[k]!).val = INV k) (i : Usize) (hi : i.val < 16) :
    Array.index_usize a i ⦃ r => r.val = INV i.val ⦄ := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  refine spec_mono (Array.index_usize_spec a i hl) fun r e => ?_
  rw [e, ← h _ hi, getElem!_pos a.val _ hl]
theorem series_spec (x : U128) (n : Usize) (hx : x.val ≤ 2 ^ 126) (hn : n.val ≤ 7) : fixed.series x n ⦃ e o =>
    e.val = (ser (mul x.val x.val) n.val n.val).1 ∧ o.val = mul (ser (mul x.val x.val) n.val n.val).2 x.val ⦄ := by
  unfold fixed.series
  obtain ⟨s1, s2⟩ := square_small hx
  have big := usize_big
  refine spec_bind (fixed_mul_spec _ _ (by omega)) fun sq hs => ?_
  refine spec_bind inverse_spec fun a ha => ?_
  step as ⟨i, hi⟩
  refine spec_bind (inv_at ha _ (by omega)) fun ev he => ?_
  refine spec_bind inverse_spec fun a1 ha1 => ?_
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  refine spec_bind (inv_at ha1 _ (by omega)) fun od ho => ?_
  rw [← hs] at s1 ⊢
  have L : fixed.series_loop ⟨0#usize, n⟩ n sq ev od ⦃ r => r.1.val = (ser sq.val n.val n.val).1 ∧ r.2.val = (ser sq.val n.val n.val).2 ⦄ := by
    unfold fixed.series_loop
    refine index_loop _ (fun j (s : U128 × U128) => s.1.val = (ser sq.val n.val j).1 ∧ s.2.val = (ser sq.val n.val j).2) _ _ _ _
      (by simp) ⟨by rw [he, hi]; rfl, by rw [ho, hi2, hi1]; rfl⟩ ?_ ?_
    · rintro j it it' ⟨e, o⟩ hj nx ⟨h1, h2⟩
      dsimp only at h1 h2
      obtain ⟨b1, b2⟩ := ser_small (n := n.val) s1 j.val (.inl hj)
      have c1 := mul_le_right (b := sq.val) b1
      have c2 := mul_le_right (b := sq.val) b2
      rw [← h1] at c1; rw [← h2] at c2
      simp only [fixed.series_loop.body, nx, bind_tc_ok, lift]
      step as ⟨m, hm⟩
      step as ⟨k, hk⟩
      refine spec_bind inverse_spec fun b hb => ?_
      step as ⟨j1, hj1⟩
      refine spec_bind (inv_at hb _ (by omega)) fun u hu => ?_
      refine spec_bind (fixed_mul_spec _ _ (by omega)) fun v hv => ?_
      refine spec_bind inverse_spec fun b' hb' => ?_
      step as ⟨j4, hj4⟩
      step as ⟨j5, hj5⟩
      refine spec_bind (inv_at hb' _ (by omega)) fun u' hu' => ?_
      refine spec_bind (fixed_mul_spec _ _ (by omega)) fun v' hv' => ?_
      have d1 := inv_le j1.val; have d2 := inv_le j5.val
      refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
      · rw [wadd, Nat.mod_eq_of_lt (by simp only [ONE] at *; omega), hu, hv, h1, hj1, hk, hm]; rfl
      · rw [wadd, Nat.mod_eq_of_lt (by simp only [ONE] at *; omega), hu', hv', h2, hj5, hj4, hk, hm]; rfl
    · rintro it it' ⟨e, o⟩ nx h
      simp only [fixed.series_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind L fun ⟨e, o⟩ ⟨h1, h2⟩ => ?_
  dsimp only at h1 h2
  have st := starts hx n.val
  rw [← hs] at st
  refine spec_bind (fixed_mul_spec _ _ (by rw [h2]; dsimp only at st; omega)) fun r hr => ?_
  exact (spec_ok _).2 ⟨h1, by rw [hr, h2]⟩
theorem exp_down_spec (x : U128) (s : U32) (n : Usize) (hx : x.val ≤ 2 ^ 126) (hn : n.val ≤ 7) :
    fixed.exp_down x s n ⦃ r => r.val = (exp x.val s.val n.val).2 ⦄ := by
  unfold fixed.exp_down
  refine spec_bind (series_spec x n hx hn) fun ⟨e, o⟩ ⟨h1, h2⟩ => ?_
  have st := starts hx n.val
  dsimp only at h1 h2 st
  rw [exp_eq, ← h1, ← h2]; rw [← h1, ← h2] at st
  simp only [lift, bind_tc_ok]
  unfold fixed.exp_down_loop
  refine span_loop steps32 _ (fun j (d : U128) => d.val = (fun p => mul p p)^[j] (e.val - o.val)) _ _ _ _
    (by rw [wsub]; show _ = e.val - o.val; omega) ?_ ?_
  · intro j it it' d _ hj nx h
    have := iter_down st.2.2.2 (j.val + 1)
    rw [Function.iterate_succ_apply', ← h] at this
    simp only [fixed.exp_down_loop.body, nx, bind_tc_ok]
    refine spec_bind (fixed_mul_spec _ _ (this.trans_lt one_lt)) fun r hr => ?_
    exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [Function.iterate_succ_apply', ← h, hr]⟩)
  · intro it it' d nx h
    simp only [fixed.exp_down_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem exp_both_spec (x : U128) (s : U32) (n : Usize) (hx : x.val ≤ 2 ^ 126) (hn : n.val ≤ 7)
    (hu : (exp x.val s.val n.val).1 < 2 ^ 128) :
    fixed.exp_both x s n ⦃ p m => p.val = (exp x.val s.val n.val).1 ∧ m.val = (exp x.val s.val n.val).2 ⦄ := by
  unfold fixed.exp_both
  refine spec_bind (series_spec x n hx hn) fun ⟨e, o⟩ ⟨h1, h2⟩ => ?_
  have st := starts hx n.val
  dsimp only at h1 h2 st
  rw [exp_eq, ← h1, ← h2] at hu ⊢; rw [← h1, ← h2] at st
  simp only [lift, bind_tc_ok]
  unfold fixed.exp_both_loop
  refine span_loop steps32 _ (fun j (d : U128 × U128) => d.1.val = (fun p => mul p p)^[j] (e.val + o.val) ∧
    d.2.val = (fun p => mul p p)^[j] (e.val - o.val)) _ _ _ _
    ⟨by rw [wadd]; show _ = e.val + o.val; omega, by rw [wsub]; show _ = e.val - o.val; omega⟩ ?_ ?_
  · rintro j it it' ⟨u, d⟩ _ hj nx ⟨h, h'⟩
    dsimp only at h h' hu
    have a := iter_down st.2.2.2 (j.val + 1)
    have b := iter_grows (a := e.val + o.val) (by omega) (show j.val + 1 ≤ s.val from hj)
    rw [Function.iterate_succ_apply', ← h'] at a
    rw [Function.iterate_succ_apply', ← h] at b
    simp only [fixed.exp_both_loop.body, nx, bind_tc_ok]
    refine spec_bind (fixed_mul_spec _ _ (b.trans_lt hu)) fun r hr => ?_
    refine spec_bind (fixed_mul_spec _ _ (a.trans_lt one_lt)) fun r' hr' => ?_
    exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [Function.iterate_succ_apply', ← h, hr], by rw [Function.iterate_succ_apply', ← h', hr']⟩)
  · rintro it it' ⟨u, d⟩ nx h
    simp only [fixed.exp_both_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem mask_spec (bit : U64) (c : Prop) [Decidable c] (h : bit.val = if c then 1 else 0) : fixed.mask bit ⦃ m => Mask m c ⦄ := by
  unfold fixed.mask
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (shl _ _ 64 rfl (by omega)) fun i2 e => ?_
  refine (spec_ok _).2 (Mask.of_val ?_)
  rw [UScalar.val_or, e, up, hw, hi, h]
  split <;> decide
theorem choose_spec (m a b : U128) {c : Prop} [Decidable c] (h : Mask m c) : fixed.choose m a b ⦃ r => r = if c then a else b ⦄ := by
  unfold fixed.choose
  have ha := lt128 a; have hb := lt128 b
  have hw : Mask (UScalar.cast .U64 m) c := Mask.of_val (by rw [c64, h.val]; split <;> decide)
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr _ _ 64 rfl (by omega)) fun i e1 => ?_
  refine spec_bind (shr _ _ 64 rfl (by omega)) fun i2 e2 => ?_
  refine spec_bind (shl _ _ 64 rfl (by omega)) fun i6 e3 => ?_
  refine (spec_ok _).2 (UScalar.eq_of_val_eq ?_)
  rw [up, UScalar.val_xor, hw.and_left, c64, c64, e1, e2, UScalar.val_xor] at e3
  rw [UScalar.val_or, up, UScalar.val_xor, hw.and_left, c64, c64, UScalar.val_xor, e3]
  have join (z : ℕ) (hz : z < 2 ^ 128) : z / 2 ^ 64 % 2 ^ 64 * 2 ^ 64 % 2 ^ 128 ||| z % 2 ^ 64 = z := by
    rw [Nat.mod_eq_of_lt (a := z / 2 ^ 64) (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm,
      ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity))]; omega
  split
  · rw [← Nat.xor_mod_two_pow, ← Nat.xor_mod_two_pow, ← Nat.xor_div_two_pow, Nat.xor_comm a.val, ← Nat.xor_assoc, Nat.xor_self,
      Nat.zero_xor, join _ ha]
  · rw [Nat.xor_zero, Nat.xor_zero, join _ hb]
theorem coin_spec (b : Slice U8) (i : Usize) (h : i.val + 14 ≤ b.length) :
    fixed.coin b i ⦃ r => r.val = num (bytes b.val) i.val 14 ∧ r.val < 2 ^ 112 ⦄ := by
  unfold fixed.coin
  have hb := b.property
  step as ⟨s, back, hs, hl, hback⟩
  step as ⟨j, hj⟩
  step as ⟨s1, h1, hl1⟩
  step as ⟨s2, h2⟩
  have e : bytes (back s2).val = Fips204.part (bytes b.val) i.val 14 ++ List.replicate 2 0 := by
    have l1 : s1.val.length = 14 := by have : s1.length = s1.val.length := rfl; omega
    rw [hback, h2, List.setSlice!, l1, h1, hj]
    simp [List.slice, Fips204.part, bytes_take, bytes_drop, List.take_take]
    rfl
  have hp : (Fips204.part (bytes b.val) i.val 14).length = 14 := by simp [Fips204.part]; simp at h; omega
  have := number_lt (Fips204.part (bytes b.val) i.val 14)
  rw [hp] at this
  rw [u128_from_le, e, number_zeros]
  exact ⟨rfl, this.trans_le (by norm_num)⟩
end Fx
end Refine.Ogive
