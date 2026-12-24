import Refine.RimeOpen.Proof.Links
/-! # rule.rs: steps on words of 128 bits -/
noncomputable section
namespace Rime.Tie.OpenTie.Rule
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed

theorem u128_size : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
theorem size128 : UScalar.size UScalarTy.U128 = 2 ^ 128 := by simpa using u128_size
theorem size64 : UScalar.size UScalarTy.U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem max128 : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
theorem lt128 (x : U128) : x.val < 2 ^ 128 := by have := x.hBounds; simpa using this
theorem lt64 (x : U64) : x.val < 2 ^ 64 := by have := x.hBounds; simpa using this
theorem dn (x : U128) : lift (UScalar.cast .U64 x) ⦃ y => y.val = x.val % 2 ^ 64 ⦄ := (spec_ok _).2 (UScalar.cast_val_eq ..)
theorem up (x : U64) : lift (UScalar.cast .U128 x) ⦃ y => y.val = x.val ⦄ :=
  (spec_ok _).2 ((UScalar.cast_val_eq ..).trans (Nat.mod_eq_of_lt ((lt64 x).trans (by norm_num))))
theorem wsub (x y : U128) : lift (core.num.U128.wrapping_sub x y) ⦃ z => z.val = if y.val ≤ x.val then x.val - y.val else x.val + 2 ^ 128 - y.val ⦄ :=
  (spec_ok _).2 (by
    have := lt128 x
    have := lt128 y
    rw [core.num.U128.wrapping_sub_val_eq, size128]; split_ifs <;> omega)
theorem shr (x : U128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : x >>> k ⦃ y => y.val = x.val / 2 ^ n ⦄ := by
  step as ⟨y, hy, _⟩
  rw [hy, Nat.shiftRight_eq_div_pow, hk, Int.toNat_natCast]
theorem shl (x : U128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : x <<< k ⦃ y => y.val = x.val * 2 ^ n % 2 ^ 128 ⦄ := by
  step as ⟨y, hy, _⟩
  rw [hy, Nat.shiftLeft_eq, u128_size, hk, Int.toNat_natCast]
theorem pow2 (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : 1#u128 <<< k ⦃ y => y.val = 2 ^ n ⦄ :=
  spec_mono (shl _ k n hk hn) fun y h => by
    rw [h, show (1#u128).val = 1 from rfl, one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hn)]
theorem mul (x y : U128) (h : x.val * y.val < 2 ^ 128) : x * y ⦃ z => z.val = x.val * y.val ⦄ :=
  U128.mul_spec (by rw [max128]; omega)
theorem add (x y : U128) (h : x.val + y.val < 2 ^ 128) : x + y ⦃ z => z.val = x.val + y.val ⦄ :=
  U128.add_spec (by rw [max128]; omega)
theorem box {T : Type} (x : T) : core.hint.black_box x = ok x := rfl

theorem lt_spec (x y : U128) : rule.lt x y ⦃ r => r.val = if x.val < y.val then 1 else 0 ⦄ := by
  unfold rule.lt
  have := lt128 x
  have := lt128 y
  refine spec_bind (dn x) fun a ha => spec_bind (up a) fun a' ha' => spec_bind (dn y) fun b hb => spec_bind (up b) fun b' hb' =>
    spec_bind (wsub a' b') fun c hc => spec_bind (shr c _ 127 rfl (by omega)) fun low hl => spec_bind (shr x _ 64 rfl (by omega)) fun d hd =>
    spec_bind (shr y _ 64 rfl (by omega)) fun e he => spec_bind (wsub d e) fun f hf => spec_bind (wsub f low) fun g hg =>
    spec_bind (shr g _ 127 rfl (by omega)) fun h hh => spec_bind (dn h) fun i hi => (spec_ok _).2 ?_
  have e1 : low.val = if a'.val < b'.val then 1 else 0 := by split_ifs at hc ⊢ <;> omega
  have e2 : d.val < 2 ^ 64 ∧ e.val < 2 ^ 64 := by omega
  have e3 : h.val = if d.val < e.val + low.val then 1 else 0 := by
    have : low.val ≤ 1 := by rw [e1]; split_ifs <;> omega
    clear hd he hl hc e1 hi; split_ifs at hf hg ⊢ <;> omega
  rw [hi, e3, e1]; clear e3 e1 hi hh hg hf hl hc
  split_ifs <;> omega
/-- One half of select. -/
theorem pick (m x y : U64) (b : ℕ) (hm : m.val = if b = 1 then 2 ^ 64 - 1 else 0) : (y ^^^ (m &&& (x ^^^ y))).val = if b = 1 then x.val else y.val := by
  rw [UScalar.val_xor, UScalar.val_and, hm]
  split_ifs
  · rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lt64 _), UScalar.val_xor, Nat.xor_comm x.val, ← Nat.xor_assoc,
      Nat.xor_self, Nat.zero_xor]
  · rw [Nat.zero_and, Nat.xor_zero]
theorem select_spec (bit : U64) (hb : bit.val ≤ 1) (x y : U128) :
    rule.select bit x y ⦃ r => r.val = if bit.val = 1 then x.val else y.val ⦄ := by
  unfold rule.select
  have := lt128 x
  have := lt128 y
  have hm : (core.num.U64.wrapping_sub 0#u64 bit).val = if bit.val = 1 then 2 ^ 64 - 1 else 0 := by
    rw [core.num.U64.wrapping_sub_val_eq, size64, show (0#u64).val = 0 from rfl]; split_ifs <;> omega
  rw [lift, bind_tc_ok, box, bind_tc_ok]
  refine spec_bind (shr x _ 64 rfl (by omega)) fun a ha => spec_bind (dn a) fun x1 h1 => spec_bind (dn x) fun x0 h0 =>
    spec_bind (shr y _ 64 rfl (by omega)) fun b hb' => spec_bind (dn b) fun y1 g1 => spec_bind (dn y) fun y0 g0 => ?_
  rw [lift, bind_tc_ok, lift, bind_tc_ok, lift, bind_tc_ok]
  refine spec_bind (up _) fun c hc => spec_bind (shl c _ 64 rfl (by omega)) fun d hd => ?_
  rw [lift, bind_tc_ok, lift, bind_tc_ok, lift, bind_tc_ok]
  refine spec_bind (up _) fun e he => (spec_ok _).2 ?_
  rw [pick _ _ _ _ hm] at hc he
  have l : e.val < 2 ^ 64 := by rw [he]; split_ifs <;> omega
  have k : c.val * 2 ^ 64 % 2 ^ 128 = 2 ^ 64 * c.val := by rw [hc]; split_ifs <;> omega
  rw [UScalar.val_or, hd, k, ← Nat.two_pow_add_eq_or_of_lt l, hc, he]
  split_ifs <;> omega
theorem ibounds (x : I128) : -2 ^ 127 ≤ x.val ∧ x.val < 2 ^ 127 := by scalar_tac
theorem wrap (x : I128) : lift (IScalar.hcast .U128 x) ⦃ y => (y.val : ℤ) = x.val % 2 ^ 128 ⦄ := (spec_ok _).2 (by
  rw [IScalar.hcast_val_eq]; exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num)))
theorem at_least_zero_spec (x : I128) : rule.at_least_zero x ⦃ r => r.val = x.val.toNat ⦄ := by
  unfold rule.at_least_zero
  have := ibounds x
  refine spec_bind (wrap x) fun a ha => spec_bind (shr a _ 127 rfl (by omega)) fun b hb => spec_bind (dn b) fun c hc =>
    spec_bind (wrap x) fun d hd => spec_mono (select_spec c (by omega) _ d) fun r hr => ?_
  rw [hr, show (0#u128).val = 0 from rfl]
  split_ifs <;> omega
theorem mul_shr96_spec (x y : U128) (hx : x.val ≤ 2 ^ 96) (hy : y.val < 2 ^ 96) :
    rule.mul_shr96 x y ⦃ r => r.val = x.val * y.val / 2 ^ 96 ⦄ := by
  unfold rule.mul_shr96
  refine spec_bind (shr x _ 64 rfl (by omega)) fun x1 h1 => spec_bind (dn x) fun a ha => spec_bind (up a) fun x0 h0 =>
    spec_bind (shr y _ 64 rfl (by omega)) fun y1 g1 => spec_bind (dn y) fun b hb => spec_bind (up b) fun y0 g0 => ?_
  have p00 : x0.val * y0.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have p10 : x1.val * y0.val ≤ 2 ^ 32 * 2 ^ 64 := Nat.mul_le_mul (by omega) (by omega)
  have p01 : x0.val * y1.val ≤ 2 ^ 64 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  have p11 : x1.val * y1.val ≤ 2 ^ 32 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by omega)
  have all : x.val * y.val = x1.val * y1.val * 2 ^ 128 + (x1.val * y0.val + x0.val * y1.val) * 2 ^ 64 + x0.val * y0.val := by
    rw [show x.val = x1.val * 2 ^ 64 + x0.val by omega, show y.val = y1.val * 2 ^ 64 + y0.val by omega]; ring
  refine spec_bind (mul x0 y0 (by omega)) fun low hl => spec_bind (mul x1 y0 (by omega)) fun c hc => spec_bind (mul x0 y1 (by omega)) fun d hd =>
    spec_bind (add c d (by omega)) fun mid hm => spec_bind (shr low _ 64 rfl (by omega)) fun e he => spec_bind (dn mid) fun f hf =>
    spec_bind (up f) fun f' hf' => spec_bind (add e f' (by omega)) fun s hs => spec_bind (mul x1 y1 (by omega)) fun i hi =>
    spec_bind (shr mid _ 64 rfl (by omega)) fun j hj => spec_bind (add i j (by omega)) fun k hk => spec_bind (shr s _ 64 rfl (by omega)) fun l hl' =>
    spec_bind (add k l (by omega)) fun high hh => spec_bind (pow2 _ 32 rfl (by omega)) fun m hm' =>
    spec_bind (mul high m (by rw [hm']; omega)) fun n hn => spec_bind (dn s) fun o ho => spec_bind (up o) fun o' ho' =>
    spec_bind (shr o' _ 32 rfl (by omega)) fun p hp => ?_
  rw [hm'] at hn
  refine spec_mono (add n p (by omega)) fun r hr => ?_
  rw [all]; omega
theorem le_shl32_spec (x y : U128) (hy : y.val ≤ 2 ^ 96) :
    rule.le_shl32 x y ⦃ r => r.val = if x.val ≤ 2 ^ 32 * y.val then 1 else 0 ⦄ := by
  unfold rule.le_shl32
  have := lt128 x
  refine spec_bind (shr y _ 96 rfl (by omega)) fun a ha => spec_bind (dn a) fun b hb => spec_bind (shl y _ 32 rfl (by omega)) fun c hc =>
    spec_bind (lt_spec c x) fun d hd => ?_
  rw [lift, bind_tc_ok, spec_ok, UScalar.val_or, UScalar.val_xor, hd, show (1#u64).val = 1 from rfl]
  obtain e | e : b.val = 0 ∨ b.val = 1 := by omega
  all_goals rw [e]; split_ifs <;> first | rfl | omega

theorem root_spec (x : U128) : rule.root x ⦃ r => r.val = x.val.sqrt ⦄ := by
  unfold rule.root rule.root_loop
  have hx := lt128 x
  have h1 := Nat.sqrt_le x.val
  have h2 := Nat.lt_succ_sqrt x.val
  generalize x.val.sqrt = s at h1 h2 ⊢
  refine span_loop steps32 _ (fun k (o : U128) => o.val + 2 ^ (64 - k) ≤ 2 ^ 64 ∧ o.val ≤ s ∧ s < o.val + 2 ^ (64 - k)) _ _ _ _
    ⟨by simp, by simp, ?_⟩ ?_ ?_
  · show s < 0 + 2 ^ 64
    by_contra h
    have : 2 ^ 64 * 2 ^ 64 ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
    omega
  · rintro k it it' o - hk e ⟨h3, h4, h5⟩
    have hk' : k.val < 64 := hk
    unfold rule.root_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨b, hb, _⟩
    have hp : 2 ^ i.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have p0 := Nat.two_pow_pos i.val
    have eb : b.val = 2 ^ i.val := by rw [hb, Nat.shiftLeft_eq, one_mul, u128_size, Nat.mod_eq_of_lt (by omega)]
    rw [show 64 - k.val = i.val + 1 by omega, pow_succ] at h3 h5
    refine spec_bind (add o b (by omega)) fun c hc => ?_
    have cc : c.val * c.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
    refine spec_bind (mul c c (by omega)) fun d hd => spec_bind (lt_spec x d) fun f hf =>
      spec_bind (select_spec f (by rw [hf]; split_ifs <;> omega) o c) fun r hr => (spec_ok _).2 (.inl ⟨r, rfl, ?_⟩)
    rw [show 64 - (k.val + 1) = i.val by omega, hr, hf]
    by_cases l : x.val < d.val
    · have : s < c.val := by
        by_contra h
        have : c.val * c.val ≤ s * s := Nat.mul_le_mul (by omega) (by omega)
        omega
      simp only [l, if_true]; omega
    · have : c.val ≤ s := by
        by_contra h
        have : (s + 1) * (s + 1) ≤ c.val * c.val := Nat.mul_le_mul (by omega) (by omega)
        simp only [Nat.succ_eq_add_one] at h2; omega
      simp only [l, if_false, zero_ne_one]; omega
  · rintro it it' o e ⟨-, h4, h5⟩
    unfold rule.root_loop.body
    simp only [e, bind_tc_ok]
    have : s < o.val + 1 := h5
    exact (spec_ok _).2 ⟨_, rfl, by omega⟩

theorem exp_spec (t : Array U128 80#usize) {Z : ℕ} (ht : ExpsAre t Z) (x : I128) :
    rule.exp t x ⦃ r => (r.val : ℤ) = expOf (powers (2 ^ 32 * Z) 80 160) x.val ∧ r.val ≤ 2 ^ 96 ⦄ := by
  unfold rule.exp rule.exp_loop
  refine spec_bind (at_least_zero_spec x) fun a ha => spec_bind (pow2 _ 80 rfl (by omega)) fun b hb => spec_bind (lt_spec a b) fun c hc =>
    spec_bind (pow2 _ 80 rfl (by omega)) fun d hd => ?_
  step as ⟨e, he⟩
  refine spec_bind (select_spec c (by rw [hc]; split_ifs <;> omega) a e) fun y hy => spec_bind (pow2 _ 96 rfl (by omega)) fun s hs => ?_
  have ey : y.val = (min x.val (2 ^ 80 - 1)).toNat := by
    rw [hy, hc, he, hd, ha, hb]
    by_cases l : x.val.toNat < 2 ^ 80 <;> simp only [l, if_true, if_false, zero_ne_one] <;> omega
  rw [expOf, ← ey]
  unfold ExpsAre at ht
  generalize powers (2 ^ 32 * Z) 80 160 = T at ht ⊢
  refine index_loop _ (fun k (o : U128) => (o.val : ℤ) = (List.range k).foldl
    (fun a j => if y.val.testBit j then a * T.getD j 0 / 2 ^ 96 else a) (2 ^ 96) ∧ o.val ≤ 2 ^ 96) _ _ _ _ (by simp)
    ⟨by rw [hs]; rfl, hs.le⟩ ?_ ?_
  · rintro k it it' o hk e ⟨h1, h2⟩
    have hk' : k.val < 80 := hk
    unfold rule.exp_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, hi, _⟩
    rw [lift, bind_tc_ok]
    refine spec_bind (dn _) fun bit hbit => spec_bind (array_index t k hk) fun w hw => ?_
    obtain ⟨w1, w2⟩ := ht ⟨k.val, hk'⟩
    rw [← hw] at w1 w2
    dsimp only at w1
    have eb : bit.val = if y.val.testBit k.val then 1 else 0 := by
      rw [hbit, UScalar.val_and, hi, show (1#u128).val = 1 from rfl, Nat.and_one_is_mod, Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
      obtain z | z := Nat.mod_two_eq_zero_or_one (y.val >>> k.val) <;> simp [z]
    refine spec_bind (mul_shr96_spec o w h2 w2) fun m hm => spec_bind (select_spec bit (by rw [eb]; split_ifs <;> omega) m o) fun r hr =>
      (spec_ok _).2 ⟨r, rfl, ?_⟩
    have : o.val * w.val / 2 ^ 96 ≤ 2 ^ 96 := Nat.div_le_of_le_mul (Nat.mul_le_mul h2 w2.le)
    rw [List.range_succ, List.foldl_append, ← h1, hr, eb, List.foldl_cons, List.foldl_nil, ← w1]
    cases y.val.testBit k.val <;> simp only [if_true, if_false, zero_ne_one, Bool.false_eq_true]
    exacts [⟨trivial, h2⟩, ⟨by rw [hm]; push_cast; rfl, hm ▸ this⟩]
  · rintro it it' o e h
    unfold rule.exp_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Rime.Tie.OpenTie.Rule
