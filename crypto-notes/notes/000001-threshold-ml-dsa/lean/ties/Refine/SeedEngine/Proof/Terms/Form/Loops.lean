import Refine.SeedEngine.Proof.Terms.Base
/-! # Loops on planes of words -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Terms

theorem vec_setSlice {T : Type} (x : alloc.vec.Vec T) (i : ℕ) (l : List T) : (x.setSlice! i l).val = x.val.setSlice! i l := by
  simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
theorem bit_of_slice {l : List U64} {a w i : ℕ} (h : a + w ≤ l.length) (hi : i < 64 * w) : bit (l.slice a (a + w)) i = bit l (64 * a + i) := by
  rw [bit_eq, bit_eq, List.getElem!_slice _ _ _ _ (by omega), Nat.mul_add_div (by norm_num), Nat.mul_add_mod]
theorem bit_of_setSlice {l p : List U64} {a : ℕ} (h : a + p.length ≤ l.length) (j : ℕ) :
    bit (l.setSlice! a p) j = if 64 * a ≤ j ∧ j < 64 * (a + p.length) then bit p (j - 64 * a) else bit l j := by
  rw [bit_eq, bit_eq, bit_eq]
  split
  · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), show (j - 64 * a) % 64 = j % 64 by omega, show (j - 64 * a) / 64 = j / 64 - a by omega]
  · rw [List.getElem!_setSlice!_same _ _ _ _ (by omega)]

/-- A loop that writes plane e at turn e, or leaves it if it holds the bits G e already. -/
theorem plane_loop {β : Type} (body : Span × alloc.vec.Vec U64 → Result (ControlFlow (Span × alloc.vec.Vec U64) β))
    (fin : alloc.vec.Vec U64 → β) (G : ℕ → ℕ → Bool) (n : Usize) (w : ℕ) (s : alloc.vec.Vec U64) (hl : s.val.length = n.val * w)
    (hs : ∀ (e : Usize) it it' (x : alloc.vec.Vec U64), e.val < n.val → nextOf it = ok (some e, it') → x.val.length = n.val * w →
      e.val * w + w ≤ n.val * w → (∀ i < 64 * w, bit x.val (64 * (e.val * w) + i) = bit s.val (64 * (e.val * w) + i)) →
      body (it, x) ⦃ r => ∃ y, r = .cont (it', y) ∧ ((y = x ∧ ∀ i < 64 * w, bit s.val (64 * (e.val * w) + i) = G e.val i) ∨
        ∃ p, y.val = x.val.setSlice! (e.val * w) p ∧ p.length = w ∧ ∀ i < 64 * w, bit p i = G e.val i) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done (fin x) ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => ∃ y, r = fin y ∧ y.val.length = n.val * w ∧ ∀ e < n.val, ∀ i < 64 * w, bit y.val (64 * (e * w) + i) = G e i ⦄ := by
  refine index_loop body (fun k x => x.val.length = n.val * w ∧ ∀ e < n.val, ∀ i < 64 * w,
    bit x.val (64 * (e * w) + i) = if e < k then G e i else bit s.val (64 * (e * w) + i)) _ _ n s (by simp) ⟨hl, by simp⟩ ?_ ?_
  · rintro e it it' x he h ⟨l, p⟩
    have hw : e.val * w + w ≤ n.val * w := by
      have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt he); rwa [Nat.succ_mul] at this
    refine spec_mono (hs e it it' x he h l hw fun i hi => by rw [p _ he i hi, if_neg (by omega)]) ?_
    rintro _ ⟨y, rfl, ⟨rfl, g⟩ | ⟨z, g1, g2, g3⟩⟩
    · refine ⟨_, rfl, l, fun d hd i hi => ?_⟩
      rw [p d hd i hi]
      by_cases c : d = e.val
      · subst c; rw [if_neg (by omega), if_pos (by omega), g i hi]
      · exact if_congr (by omega) rfl rfl
    · refine ⟨_, rfl, by rw [g1, List.length_setSlice!, l], fun d hd i hi => ?_⟩
      rw [g1, bit_of_setSlice (by omega), g2]
      rcases lt_trichotomy d e.val with c | rfl | c
      · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c); rw [Nat.succ_mul] at this
        rw [if_neg (by omega), p d hd i hi, if_pos c, if_pos (by omega)]
      · rw [if_pos (by omega), if_pos (by omega), Nat.add_sub_cancel_left, g3 i hi]
      · have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt c); rw [Nat.succ_mul] at this
        rw [if_neg (by omega), p d hd i hi, if_neg (by omega), if_neg (by omega)]
  · rintro it it' x h ⟨l, p⟩
    exact spec_mono (hd it it' x h) fun _ r => ⟨_, r, x, rfl, l, fun e he i hi => by rw [p e he i hi, if_pos he]⟩

theorem flip_all_spec (words : Slice U64) (count : Usize) (h : (count.val + 63) / 64 ≤ words.val.length) :
    terms.flip_all words count ⦃ r => r.val.length = words.val.length ∧ ∀ i, bit r.val i = (bit words.val i ^^ decide (i < count.val)) ⦄ := by
  unfold terms.flip_all terms.flip_all_loop
  step as ⟨n, hn⟩
  refine spec_bind (write_loop (·.val) _ (fun j v => ∀ t < 64, v.val.testBit t = !(words.val[j]!).val.testBit t) _ words (by omega) ?_ ?_) ?_
  · rintro i it it' s hi e l p
    simp only [terms.flip_all_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    refine ⟨_, z, rfl, by simp [hs], fun t ht => ?_⟩
    rw [← p, getElem!_pos s.val _ (by omega), ← ha, hz]
    show (~~~ a.bv).getLsbD t = !a.bv.getLsbD t
    simp [ht]
  · rintro it it' s e
    simp [terms.flip_all_loop.body, e]
  · rintro r ⟨l, p, q⟩
    have first : ∀ i, bit r.val i = (bit words.val i ^^ decide (i / 64 < n.val)) := fun i => by
      by_cases hi : i / 64 < n.val
      · rw [bit_eq, bit_eq, p _ hi _ (by omega)]; simp [hi]
      · rw [bit_eq, bit_eq, q _ (by omega)]; simp [hi]
    step as ⟨b, hb⟩
    split
    · have : count.val % 64 = 0 := by rw [← hb]; assumption
      exact spec_ok _ |>.2 ⟨l, fun i => by rw [first]; congr 2; apply propext; omega⟩
    · have : count.val % 64 ≠ 0 := by rw [ne_eq, ← hb]; assumption
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      have e2 : i2.val = 2 ^ i1.val := by
        rw [h2, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt]
        rw [U64.size_eq]; exact Nat.pow_lt_pow_right (a := 2) (n := 64) (by norm_num) (by omega)
      have : 1 ≤ i2.val := e2 ▸ Nat.one_le_two_pow
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨i6, h6⟩
      step as ⟨s, hs⟩
      refine ⟨by simp [hs, l], fun i => ?_⟩
      rw [show s.val = r.val.set i4.val i6 by rw [hs]; simp, Copy.bit_set _ _ _ (by omega)]
      split
      · rw [h6, UScalar.val_xor, Nat.testBit_xor, h5, Copy.bit_at _ _ _ _ (by omega), show 64 * i4.val + i % 64 = i by omega, first,
          show i3.val = 2 ^ i1.val - 1 by omega, Nat.testBit_two_pow_sub_one, decide_eq_false (p := _ < n.val) (by omega), Bool.xor_false]
        congr 2; apply propext; omega
      · rw [first]; congr 2; apply propext; omega

/-- Each plane times the public bits. -/
theorem and_spec (n w : Usize) (out : alloc.vec.Vec U64) (bits : Slice U64) (ho : out.val.length = n.val * w.val) (hb : bits.val.length = w.val) :
    terms.linear_loop2 ⟨0#usize, n⟩ w out bits ⦃ r => r.val.length = n.val * w.val ∧ ∀ e < n.val, ∀ i < 64 * w.val,
      bit r.val (64 * (e * w.val) + i) = (bit out.val (64 * (e * w.val) + i) && bit bits.val i) ⦄ := by
  unfold terms.linear_loop2
  have big : n.val * w.val ≤ Usize.max := ho ▸ out.property
  refine spec_mono (plane_loop _ id (fun e i => bit out.val (64 * (e * w.val) + i) && bit bits.val i) n w.val out ho ?_ ?_) ?_
  · rintro e it it' x he h l hw p
    simp only [terms.linear_loop2.body, h, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have : i2.val * w.val = e.val * w.val + w.val := by rw [h2, Nat.add_mul, one_mul]
    step as ⟨i3, h3⟩
    step as ⟨plane, back, g1, g2, g3⟩
    have lp : plane.val.length = w.val := by have : plane.val.length = _ := g2; omega
    unfold terms.linear_loop2_loop0
    refine spec_bind (write_loop (·.val) _ (fun j v => v.val = (plane.val[j]!).val &&& (bits.val[j]!).val) _ plane (by omega) ?_ ?_) ?_
    · rintro i it it' s hi e l p
      simp only [terms.linear_loop2_loop0.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      step as ⟨b, hb'⟩
      step as ⟨z, hz⟩
      step as ⟨s', hs⟩
      refine ⟨_, z, rfl, by simp [hs], ?_⟩
      rw [← p, getElem!_pos s.val _ (by omega), getElem!_pos bits.val _ (by omega), ← ha, ← hb', hz, UScalar.val_and]
    · rintro it it' s e
      simp [terms.linear_loop2_loop0.body, e]
    · rintro r ⟨l', q, -⟩
      refine spec_ok _ |>.2 ⟨_, rfl, .inr ⟨r.val, by rw [g3, h1, vec_setSlice], by omega, fun i hi => ?_⟩⟩
      rw [← p i hi, ← bit_of_slice (w := w.val) (by omega) hi, bit_eq, q _ (by omega), Nat.testBit_and, ← bit_eq, ← bit_eq, g1, h1,
        show i3.val = e.val * w.val + w.val by omega]
  · rintro it it' s e
    simp [terms.linear_loop2.body, e]
  · rintro _ ⟨y, rfl, h⟩; exact h

/-- One run of lanes, copied in each plane. -/
theorem concat_run_spec (W : Words64) (n w to' from' len st : Usize) (out : alloc.vec.Vec U64) (source : Slice U64) (hw' : w.val < 2 ^ 56)
    (hst : st.val < 2 ^ 56) (ho : out.val.length = n.val * w.val) (hs : source.val.length = n.val * st.val) (h1 : to'.val + len.val ≤ 64 * w.val)
    (h2 : from'.val + len.val ≤ 64 * st.val) (hz : ∀ e < n.val, ∀ i < len.val, bit out.val (64 * (e * w.val) + (to'.val + i)) = false) :
    terms.linear_loop3_loop0 ⟨0#usize, n⟩ w out to' from' len source st ⦃ r => r.val.length = n.val * w.val ∧ ∀ e < n.val, ∀ i < 64 * w.val,
      bit r.val (64 * (e * w.val) + i) = if to'.val ≤ i ∧ i < to'.val + len.val then bit source.val (64 * (e * st.val) + (from'.val + (i - to'.val)))
        else bit out.val (64 * (e * w.val) + i) ⦄ := by
  unfold terms.linear_loop3_loop0
  have big : n.val * w.val ≤ Usize.max := ho ▸ out.property
  have big' : n.val * st.val ≤ Usize.max := hs ▸ source.property
  refine spec_mono (plane_loop _ id (fun e i => if to'.val ≤ i ∧ i < to'.val + len.val then
    bit source.val (64 * (e * st.val) + (from'.val + (i - to'.val))) else bit out.val (64 * (e * w.val) + i)) n w.val out ho ?_ ?_) ?_
  · rintro e it it' x he h l hw p
    have hw2 : e.val * st.val + st.val ≤ n.val * st.val := by
      have := Nat.mul_le_mul_right st.val (Nat.succ_le_of_lt he); rwa [Nat.succ_mul] at this
    simp only [terms.linear_loop3_loop0.body, h, bind_tc_ok]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    have : i1.val * st.val = e.val * st.val + st.val := by rw [e1, Nat.add_mul, one_mul]
    step as ⟨i2, e2⟩
    step as ⟨plane, g1, g2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have : i4.val * w.val = e.val * w.val + w.val := by rw [e4, Nat.add_mul, one_mul]
    step as ⟨i5, e5⟩
    step as ⟨s, back, g3, g4, g5⟩
    have lp : plane.val.length = st.val := by have : plane.val.length = _ := g2; omega
    have ls : s.val.length = w.val := by have : s.val.length = _ := g4; omega
    have bs : ∀ i < 64 * w.val, bit s.val i = bit out.val (64 * (e.val * w.val) + i) := fun i hi => by
      rw [← p i hi, g3, e3, show i5.val = e.val * w.val + w.val by omega, bit_of_slice (by omega) hi]
    refine spec_bind (copy_bits_spec W s plane to' from' len (by omega) (by omega) (by omega) (by omega)
      fun i hi => by rw [bs _ (by omega), hz _ he i hi]) ?_
    rintro r ⟨l', q⟩
    refine spec_ok _ |>.2 ⟨_, rfl, .inr ⟨r.val, by rw [g5, e3, vec_setSlice], by omega, fun i hi => ?_⟩⟩
    rw [q]
    split
    · rw [g1, e0, show i2.val = e.val * st.val + st.val by omega, bit_of_slice (by omega) (by omega)]
    · exact bs i hi
  · rintro it it' s e
    simp [terms.linear_loop3_loop0.body, e]
  · rintro _ ⟨y, rfl, h⟩; exact h

end Terms
end Refine.SeedEngine.Batch.Proof
