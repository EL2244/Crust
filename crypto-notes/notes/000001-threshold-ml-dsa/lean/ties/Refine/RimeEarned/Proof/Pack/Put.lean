import Refine.RimeEarned.Proof.Pack.Sizes
/-! # Writing digits in groups -/
noncomputable section
namespace Refine.RimeEarned.Packing
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204
set_option linter.unusedSectionVars false

theorem byte_cast (x : U128) : byte (UScalar.cast .U8 x) = Fin.ofNat 256 x.val := Fin.ext (by simp [byte, UScalar.cast_val_eq, Fin.ofNat])
theorem or_shift (h x : U128) {c : ℕ} {v : ℕ} (hh : h.val < 2 ^ c) (hx : x.val = v * 2 ^ c) : (h ||| x).val = h.val + v * 2 ^ c :=
  Scalar.or_high hh hx
/-- The loop that sends whole bytes: k bytes of V are out, and the rest is held. -/
theorem flush_spec (base : Bytes) (V w : ℕ) (out : alloc.vec.Vec U8) (held : U128) (cnt : Usize) (k : ℕ)
    (ho : bytes out.val = base ++ le k V) (hh : held.val = V / 256 ^ k) (hc : cnt.val + 8 * k = w) (hl : base.length + w ≤ Usize.max) :
    pack.put_groups_loop0_loop0 out held cnt ⦃ o h c => bytes o.val = base ++ le (w / 8) V ∧ h.val = V / 256 ^ (w / 8) ∧ c.val = w % 8 ⦄ := by
  unfold pack.put_groups_loop0_loop0
  refine loop.spec_decr_nat (fun x => x.2.2.val)
    (fun x => ∃ k, bytes x.1.val = base ++ le k V ∧ x.2.1.val = V / 256 ^ k ∧ x.2.2.val + 8 * k = w) _ _ _ ?_ ⟨k, ho, hh, hc⟩
  rintro ⟨o, h, c⟩ ⟨k, ho, hh, hc⟩
  dsimp only at ho hh hc
  simp only [pack.put_groups_loop0_loop0.body]
  have hlen : o.val.length = base.length + k := by simpa using congrArg List.length ho
  split
  · next d =>
    have d : 8 ≤ c.val := d
    step as ⟨i, hi⟩
    step as ⟨o1, h1⟩
    step as ⟨h2, e2⟩
    step as ⟨c1, e3⟩
    refine ⟨⟨k + 1, ?_, ?_, by omega⟩, by omega⟩
    · rw [h1, bytes_append, ho, le_snoc, List.append_assoc, hi, ← hh, bytes_cons, byte_cast]; rfl
    · rw [e2, hh, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_succ 256]
  · next d =>
    have d : c.val < 8 := by scalar_tac
    have : w / 8 = k := by omega
    refine (spec_ok _).2 ⟨this ▸ ho, this ▸ hh, by omega⟩
theorem size_at {M n a : ℕ} (h : group M * a < n) : min (group M * a) n + size M n a = min (group M * (a + 1)) n := by
  unfold size; rw [Nat.mul_succ]; omega
theorem off_le {M n a : ℕ} (h : Fit M) : off M n a ≤ 64 * a := by
  induction a with
  | zero => simp [off]
  | succ a ih => have := h.bits (s := size M n a) (min_le_left _ _); rw [off]; omega
theorem count_le {M n : ℕ} (h : Fit M) : count M n ≤ n := by
  by_contra c
  have := (lt_count (n := n) h.2.2.1).1 (not_le.1 c)
  have := Nat.le_mul_of_pos_left n h.2.2.1
  omega
theorem at_count {M n a : ℕ} (hg : 0 < group M) (ha : a ≤ count M n) (h : ¬ group M * a < n) : a = count M n := by
  have := (lt_count (n := n) (a := a) hg).not.2 h; omega
theorem put_groups_spec (out : alloc.vec.Vec U8) (v : Slice U16) (M : U32) (h : Fit M.val) (hv : ∀ x ∈ nats v.val, x < M.val)
    (hn : v.length ≤ 2 ^ 20) (ho : out.length ≤ 2 ^ 31 + 2 ^ 20) :
    pack.put_groups out v M ⦃ r => bytes r.val = bytes out.val ++ enc M.val (nats v.val) ⦄ := by
  unfold pack.put_groups
  have h1 := h.1
  have h0 := h.2.2.1
  have big := @usize_big
  refine spec_bind (group_spec M h) fun g hg => ?_
  refine spec_bind (width_spec M g (by omega) (h.pow hg.le)) fun full hf => ?_
  obtain ⟨n, en⟩ : ∃ n, v.val.length = n := ⟨_, rfl⟩
  replace hn : n ≤ 2 ^ 20 := en ▸ hn
  have hn' : (nats v.val).length = n := by simp [en]
  let P (a : ℕ) (o : alloc.vec.Vec U8) (hd : U128) (c : Usize) : Prop :=
    bytes o.val = bytes out.val ++ le (off M.val n a / 8) (bitsToInteger (pre M.val (nats v.val) a)) ∧
    hd.val = bitsToInteger (pre M.val (nats v.val) a) / 256 ^ (off M.val n a / 8) ∧ c.val = off M.val n a % 8
  have small : ∀ a o hd c, P a o hd c → hd.val < 2 ^ c.val := by
    rintro a o hd c ⟨-, e, ec⟩
    have := bti_lt (pre M.val (nats v.val) a)
    rw [pre_length, hn'] at this
    rw [e, Nat.div_lt_iff_lt_mul (by positivity), pow256, ← pow_add, ec]
    convert this using 2; omega
  refine spec_bind (Pₘ := fun x => P (count M.val n) x.1 x.2.1 x.2.2) ?_ ?_
  · unfold pack.put_groups_loop0
    refine loop.spec_decr_nat (fun x => n - x.2.2.2.val) (fun x => ∃ a ≤ count M.val n, x.2.2.2.val = min (group M.val * a) n ∧
      P a x.1 x.2.1 x.2.2.1) _ _ _ ?_ ⟨0, by simp, by simp, by simp [off, le], by simp [pre, bitsToInteger], by simp [off]⟩
    rintro ⟨o, hd, c, i⟩ ⟨a, ha, hi, hP⟩
    dsimp only at hi hP
    have sm := small _ _ _ _ hP
    obtain ⟨e1, e2, e3⟩ := hP
    simp only [pack.put_groups_loop0.body]
    have el : v.len.val = n := by simp [en]
    split
    · next d =>
      have d : i.val < n := by scalar_tac
      have d' : group M.val * a < n := by omega
      have hs := size_at d'
      have g64 := h.2.2.2.2.1
      have sle : size M.val n a ≤ group M.val := min_le_left _ _
      step as ⟨i2, h2⟩
      refine spec_bind (Pₘ := fun e : Usize => e.val = i.val + size M.val n a) ?_ fun e he => ?_
      · split
        · next d2 => have d2 : g.val < i2.val := d2
                     step as ⟨e, he⟩; unfold size; omega
        · next d2 => have d2 : ¬ g.val < i2.val := d2
                     refine (spec_ok _).2 ?_; unfold size; omega
      have : e.val ≤ v.val.length := by omega
      step as ⟨s, es, ls⟩
      have es' : nats s.val = part (nats v.val) (group M.val * a) (group M.val) := by
        rw [es, part, nats, nats, ← List.map_drop, ← List.map_take, List.slice, show i.val = group M.val * a by omega,
          show e.val - group M.val * a = size M.val n a by omega, List.take_eq_take_min (i := group M.val), List.length_drop, en]
        rfl
      have lts : ∀ x ∈ nats s.val, x < M.val := fun x hx => hv x (List.mem_of_mem_drop (List.mem_of_mem_take (es' ▸ hx)))
      have ls' : s.val.length = size M.val n a := by have : s.val.length = e.val - i.val := ls; omega
      refine spec_bind (group_value_spec s M lts (by rw [Slice.length, ls']; exact h.pow sle)) fun x hx => ?_
      have xl : x.val < 2 ^ 64 := by
        have := ofDigits_lt _ lts
        rw [nats_length, ← hx] at this
        exact this.trans_le (ls' ▸ h.pow sle)
      have c8 : c.val < 8 := by omega
      step as ⟨i4, h4⟩
      have : x.val * 2 ^ c.val < 2 ^ 64 * 2 ^ 8 :=
        Nat.mul_lt_mul_of_lt_of_le xl (Nat.pow_le_pow_right (by norm_num) c8.le) (by norm_num)
      have h4' : i4.val = x.val * 2 ^ c.val := by
        rw [h4, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U128.size, U128.numBits]; omega)
      step as ⟨h1, e5⟩
      have e5' : h1.val = hd.val + x.val * 2 ^ c.val := by rw [e5]; exact or_shift _ _ sm h4'
      step as ⟨i5, h5⟩
      refine spec_bind (Pₘ := fun w : Usize => w.val = bits M.val (size M.val n a)) ?_ fun w hw => ?_
      · split
        · next d2 => refine (spec_ok _).2 ?_; rw [hf, ← d2, h5, he, Nat.add_sub_cancel_left]
        · step as ⟨i6, h6⟩
          have : i6.val = size M.val n a := by omega
          exact spec_mono (width_spec M i6 (by omega) (this ▸ h.pow sle)) fun r hr => by rw [hr, this]
      have := h.bits sle
      step as ⟨c1, hc⟩
      have nv := pre_value hv a
      rw [hn', ← es', ← hx] at nv
      have sp : 2 ^ off M.val n a = 256 ^ (off M.val n a / 8) * 2 ^ c.val := by rw [pow256, ← pow_add, e3]; congr 1; omega
      have ol := off_le (n := n) (a := a + 1) h
      have := count_le (n := n) h
      have := (lt_count h0).2 d'
      refine spec_bind (flush_spec (bytes out.val) (bitsToInteger (pre M.val (nats v.val) (a + 1))) (off M.val n (a + 1)) o h1 c1
        (off M.val n a / 8) ?_ ?_ (by rw [off]; omega) (by simp only [bytes_length]; scalar_tac)) ?_
      · rw [e1]; congr 1; apply le_congr
        rw [nv, sp, mul_assoc, Nat.add_mul_mod_self_left]
      · rw [e5', nv, sp, mul_assoc, Nat.add_mul_div_left _ _ (by positivity), e2, mul_comm]
      · rintro ⟨o1, h2, c2⟩ hP
        refine (spec_ok _).2 ⟨⟨a + 1, by omega, ?_, hP⟩, ?_⟩
        · show e.val = _; omega
        · show n - e.val < n - i.val; have : 0 < size M.val n a := by unfold size; omega
          omega
    · next d =>
      have d : ¬ i.val < n := by scalar_tac
      obtain rfl := at_count h0 ha (by omega)
      exact (spec_ok _).2 ⟨e1, e2, e3⟩
  · rintro ⟨o, hd, c⟩ ⟨e1, e2, e3⟩
    dsimp only at e1 e2 e3
    show (if c > 0#usize then _ else _) ⦃ _ ⦄
    rw [enc_eq h0, hn', encLen_eq, ← off_count h0]
    have ol := off_le (n := n) (a := count M.val n) h
    have := count_le (n := n) h
    have hlen : o.val.length = out.val.length + off M.val n (count M.val n) / 8 := by simpa using congrArg List.length e1
    split
    · next d =>
      have d : 0 < c.val := d
      step as ⟨i, hi⟩
      step as ⟨o1, h1⟩
      rw [h1, bytes_append, e1, show (off M.val n (count M.val n) + 7) / 8 = off M.val n (count M.val n) / 8 + 1 by omega, le_snoc,
        List.append_assoc, hi, ← e2, bytes_cons, byte_cast]; rfl
    · next d =>
      have d : ¬ 0 < c.val := d
      refine (spec_ok _).2 ?_
      rw [e1, show (off M.val n (count M.val n) + 7) / 8 = off M.val n (count M.val n) / 8 by omega]
end Refine.RimeEarned.Packing
