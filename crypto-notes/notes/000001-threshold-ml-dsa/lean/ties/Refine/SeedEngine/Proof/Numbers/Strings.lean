import Refine.SeedEngine.Proof.Numbers.Base
/-! # Sums of strings modulo P -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

/-- A loop that writes place o + i in turn i. -/
theorem write_from {T : Type} [Inhabited T] (body : Span × Slice T → Result (ControlFlow (Span × Slice T) (Slice T))) (n : Usize) (s : Slice T)
    (o : ℕ) (Q : ℕ → T → Prop) (hn : o + n.val ≤ s.val.length)
    (hs : ∀ (i : Usize) it it' (x : Slice T), i.val < n.val → nextOf it = ok (some i, it') → x.val.length = s.val.length →
      x.val[o + i.val]! = s.val[o + i.val]! → body (it, x) ⦃ r => ∃ x' v, r = .cont (it', x') ∧ Q i.val v ∧ x'.val = x.val.set (o + i.val) v ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => r.val.length = s.val.length ∧ (∀ i < n.val, Q i r.val[o + i]!) ∧
      ∀ j, j < o ∨ o + n.val ≤ j → r.val[j]! = s.val[j]! ⦄ := by
  refine index_loop _ (fun k (r : Slice T) => r.val.length = s.val.length ∧ (∀ i < k, Q i r.val[o + i]!) ∧
    ∀ j, j < o ∨ o + k ≤ j → r.val[j]! = s.val[j]!) _ _ _ s (by simp) ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
  · rintro i it it' x hi e ⟨l, p, o'⟩
    refine spec_mono (hs i it it' x hi e l (o' _ (.inr le_rfl))) ?_
    rintro _ ⟨x', v, rfl, hv, hx⟩
    refine ⟨x', rfl, by rw [hx, List.length_set, l], fun j hj => ?_, fun j hj => ?_⟩
    · rw [hx, table_set _ _ _ _ (by omega)]
      split
      · obtain rfl : j = i.val := by omega
        exact hv
      · exact p j (by omega)
    · rw [hx, table_set _ _ _ _ (by omega), if_neg (by omega), o' j (by omega)]
  · rintro it it' x e h
    exact spec_mono (hd it it' x e) fun _ c => ⟨x, c, h⟩

theorem reduce_wide (x : U128) : draw.numbers.reduce x ⦃ r => r.val = x.val % wideP ⦄ := by
  have hx : x.val < 2 ^ 128 := x.hBounds
  unfold draw.numbers.reduce
  step as ⟨i, hi⟩
  rw [Nat.shiftRight_eq_div_pow] at hi
  step with reduceP_spec i (by omega) as ⟨a, ha⟩
  have lt : a.val < 2 ^ 49 := ha ▸ (Nat.mod_lt _ wideP_pos).trans (by decide)
  step as ⟨b, hb⟩
  have hb : b.val = a.val := by rw [hb, U64.cast_U128_val_eq]
  step as ⟨c, hc⟩
  have hc : c.val = 2 ^ 60 * a.val := by
    rw [hc, hb, Pads.size128', Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  step as ⟨d, hd⟩
  have hd : d.val = 2 ^ 60 := by rw [hd, Pads.size128']; decide
  step as ⟨e, he⟩
  step as ⟨f, hf⟩
  have hf : f.val = x.val % 2 ^ 60 := by rw [hf, UScalar.val_and, he, hd, Nat.and_two_pow_sub_one_eq_mod]
  step as ⟨g, hg⟩
  have hg : g.val = 2 ^ 60 * a.val + x.val % 2 ^ 60 := by
    rw [hg, UScalar.val_or, hc, hf, Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by norm_num))]
  refine spec_mono (reduceP_spec g (by omega)) fun r hr => ?_
  rw [hr, hg, ha, hi]
  conv_rhs => rw [← Nat.div_add_mod x.val (2 ^ 60)]
  exact Nat.ModEq.add_right _ ((Nat.mod_modEq _ _).mul_left _)
theorem spareWide_lt (aes form κ s) : spareWide aes form κ s < wideRoom := by
  unfold spareWide
  cases h : List.find? _ _ with
  | none => decide
  | some y => simpa using List.find?_some h

theorem refused_bit {x r d n : U64} (hr : r.val = wideRoom) (hd : d = core.num.U64.wrapping_sub x r) (hn : n = ~~~d)
    (h : (x.val &&& n.val).testBit 63 = false) : x.val < wideRoom := by
  have hx : x.val < 2 ^ 64 := x.hBounds
  have hn : n.val.testBit 63 = !d.val.testBit 63 := by
    rw [hn]
    show (~~~d.bv).getLsbD 63 = !d.bv.getLsbD 63
    simp
  have size : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size]; rfl
  rw [Nat.testBit_and, hn, hd, core.num.U64.wrapping_sub_val_eq, hr, size, Nat.testBit_eq_decide_div_mod_eq,
    Nat.testBit_eq_decide_div_mod_eq, Pads.wideRoom_val] at h
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.not_eq_false', decide_eq_true_eq] at h
  rw [Pads.wideRoom_val]
  omega
theorem refused_spec (x : Slice U64) : draw.numbers.refused x ⦃ b => b = false → ∀ i < x.val.length, (x.val[i]!).val < wideRoom ⦄ := by
  unfold draw.numbers.refused draw.numbers.refused_loop
  refine spec_bind (index_loop _ (fun k (o : U64) => o.val.testBit 63 = false → ∀ i < k, (x.val[i]!).val < wideRoom)
    (fun o : U64 => o.val.testBit 63 = false → ∀ i < x.val.length, (x.val[i]!).val < wideRoom) _ _ _ (by simp) (by simp) ?_ ?_) fun o ho => ?_
  · rintro i it it' o hi e g
    have hi : i.val < x.val.length := by simpa using hi
    simp only [draw.numbers.refused_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec x i hi as ⟨u, hu⟩
    step with Residue.slice_at_spec x i hi as ⟨v, hv⟩
    obtain rfl : v = u := hv.trans hu.symm
    step with Pads.room_spec as ⟨r, hr⟩
    step as ⟨d, hd⟩
    step as ⟨n, hn⟩
    step as ⟨a, ha⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, fun k j hj => ?_⟩
    rw [ho, UScalar.val_or, Nat.testBit_or, Bool.or_eq_false_iff, ha, UScalar.val_and] at k
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
    · exact g k.1 j c
    · exact hu ▸ refused_bit hr hd (UScalar.eq_of_val_eq (by rw [hn])) k.2
  · rintro it it' o e g
    simp only [draw.numbers.refused_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
  · step as ⟨t, ht⟩
    simp only [ct.open, bind_tc_ok]
    refine (spec_ok _).2 fun k => ho ?_
    have k : ¬ t.val = 1 := fun c => by simp [UScalar.eq_equiv, c] at k
    have : o.val < 2 ^ 64 := o.hBounds
    rw [ht, Nat.shiftRight_eq_div_pow] at k
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not]
    omega
theorem mend_wide (W : Words64) [X : Ext] {aes} (A : Aes X aes) (k : keys.Keys) (key : Array U8 64#usize) (a : Usize) (x : Slice U64)
    (hb : a.val + 2 * x.val.length < 2 ^ 60) : draw.numbers.mend k key a x ⦃ r => r.val.length = x.val.length ∧ ∀ i < x.val.length,
      (r.val[i]!).val = if (x.val[i]!).val < wideRoom then (x.val[i]!).val else spareWide aes k.terms.long (bytes key.val) (a.val + 2 * i) ⦄ := by
  have um := umax W
  have main (n : Usize) (hn : n.val ≤ x.val.length) : draw.numbers.mend_loop ⟨0#usize, n⟩ k key a x ⦃ r => r.val.length = x.val.length ∧
      (∀ i < n.val, (r.val[0 + i]!).val = if (x.val[i]!).val < wideRoom then (x.val[i]!).val
        else spareWide aes k.terms.long (bytes key.val) (a.val + 2 * i)) ∧ ∀ j, j < 0 ∨ 0 + n.val ≤ j → r.val[j]! = x.val[j]! ⦄ := by
    unfold draw.numbers.mend_loop
    refine write_from _ n x 0 (fun i (v : U64) => v.val = if (x.val[i]!).val < wideRoom then (x.val[i]!).val
      else spareWide aes k.terms.long (bytes key.val) (a.val + 2 * i)) (by omega) ?_ ?_
    · rintro i it it' s hi e l g
      rw [Nat.zero_add] at g ⊢
      simp only [draw.numbers.mend_loop.body, e, bind_tc_ok]
      step with Residue.slice_at_spec s i (by omega) as ⟨u, hu⟩
      step with Pads.fitsPrime_spec u as ⟨c, hc⟩
      rw [hu, g] at hc
      split
      · refine (spec_ok _).2 ⟨_, u, rfl, by rw [if_pos (hc.1 ‹_›), hu, g], ?_⟩
        rw [hu, getElem!_pos s.val _ (by omega), List.set_getElem_self]
      · step as ⟨j, hj⟩
        step as ⟨j', hj'⟩
        step with spare_wide_spec A k.terms.long key j' as ⟨v, hv⟩
        step as ⟨s', hs⟩
        exact ⟨_, v, rfl, by rw [if_neg (mt hc.2 ‹_›), hv, hj', hj], by rw [hs, Slice.set_val_eq]⟩
    · rintro it it' s e
      simp only [draw.numbers.mend_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 rfl
  unfold draw.numbers.mend
  step with refused_spec x as ⟨b, hb'⟩
  cases b
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
    refine spec_mono (main 0#usize (by simp)) fun r ⟨l, _, g⟩ => ⟨l, fun i hi => ?_⟩
    rw [g i (.inr (by simp)), if_pos (hb' rfl i hi)]
  · simp only [if_true, bind_tc_ok]
    exact spec_mono (main x.len (by simp)) fun r ⟨l, g, _⟩ => ⟨l, fun i hi => by simpa using g i (by simpa using hi)⟩

theorem add128 (a b : U128) (h : a.val + b.val < 2 ^ 128) : (core.num.U128.wrapping_add a b).val = a.val + b.val := by
  rw [core.num.U128.wrapping_add, UScalar.wrapping_add_val_eq, size128'', Nat.mod_eq_of_lt h]
theorem add_strings_wide (totals : Slice U128) (x : Slice U64) (weight : U64) (own : Bool) {room : ℕ} (hl : totals.val.length = 2 * room)
    (hx : x.val.length ≤ room) (h1 : ∀ i < x.val.length, (totals.val[i]!).val + (x.val[i]!).val * weight.val < 2 ^ 128)
    (h2 : own = true → ∀ i < x.val.length, (totals.val[room + i]!).val + (x.val[i]!).val < 2 ^ 128) :
    draw.numbers.add_strings totals x weight own ⦃ r => r.val.length = 2 * room ∧ ∀ i < room,
      (r.val[i]!).val = (totals.val[i]!).val + (if i < x.val.length then (x.val[i]!).val * weight.val else 0) ∧
      (r.val[room + i]!).val = (totals.val[room + i]!).val + if own = true ∧ i < x.val.length then (x.val[i]!).val else 0 ⦄ := by
  have big := totals.property
  unfold draw.numbers.add_strings draw.numbers.add_strings_loop0 draw.numbers.add_strings_loop1
  step as ⟨rm, hrm⟩
  have hrm : rm.val = room := by rw [hrm]; simp [hl]
  refine spec_bind (write_from _ x.len totals 0 (fun i (v : U128) => v.val = (totals.val[i]!).val + (x.val[i]!).val * weight.val)
    (by simp; omega) ?_ ?_) fun t ⟨l1, p1, o1⟩ => ?_
  · rintro i it it' s hi e l g
    have hi : i.val < x.val.length := by simpa using hi
    rw [Nat.zero_add] at g ⊢
    simp only [draw.numbers.add_strings_loop0.body, e, bind_tc_ok, lift]
    step with Residue.slice_at_spec s i (by omega) as ⟨u, hu⟩
    step with Residue.slice_at_spec x i hi as ⟨v, hv⟩
    step as ⟨s', hs⟩
    have b := h1 _ hi
    rw [← hv, ← g, ← hu] at b ⊢
    have m := mul_words v weight (by omega)
    exact ⟨_, _, rfl, (add128 u _ (m ▸ b)).trans (by rw [m]), by rw [hs, Slice.set_val_eq]⟩
  · rintro it it' s e
    simp only [draw.numbers.add_strings_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  step as ⟨c, hc⟩
  have hc : c.val = if own then 1 else 0 := by rw [hc]; cases own <;> simp
  have : c.val * x.len.val ≤ Usize.max := by rw [hc]; split <;> simp
  step as ⟨n, hn⟩
  have hn : n.val = if own then x.val.length else 0 := by rw [hn, hc]; split <;> simp
  have nl : n.val ≤ x.val.length := by rw [hn]; split <;> omega
  simp only [Slice.len_val, Slice.length, Nat.zero_add] at p1 o1
  refine spec_mono (write_from _ n t room (fun i (v : U128) => v.val = (totals.val[room + i]!).val + (x.val[i]!).val) (by omega) ?_ ?_)
    fun r ⟨l2, p2, o2⟩ => ⟨by omega, fun i hi => ⟨?_, ?_⟩⟩
  · rintro i it it' s hi e l g
    have yes : own = true := by by_contra c; rw [if_neg c] at hn; omega
    simp only [draw.numbers.add_strings_loop1.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    step with Residue.slice_at_spec s j (by omega) as ⟨u, hu⟩
    step with Residue.slice_at_spec x i (by omega) as ⟨v, hv⟩
    step as ⟨j', hj'⟩
    step as ⟨s', hs⟩
    have b := h2 yes i.val (by omega)
    rw [hj, hrm, g, o1 _ (.inr (by omega))] at hu
    rw [← hv, ← hu] at b ⊢
    exact ⟨_, _, rfl, (add128 u (UScalar.cast .U128 v) (by rwa [U64.cast_U128_val_eq])).trans (by rw [U64.cast_U128_val_eq]),
      by rw [hs, Slice.set_val_eq, hj', hrm]⟩
  · rintro it it' s e
    simp only [draw.numbers.add_strings_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · rw [o2 i (.inl hi)]
    split
    · exact p1 i ‹_›
    · rw [o1 i (.inr (by omega))]; rfl
  · split
    · rename_i c; exact p2 i (by rw [hn, if_pos c.1]; exact c.2)
    · rename_i c
      rw [o2 _ (.inr (by rw [hn]; split <;> simp_all)), o1 _ (.inr (by omega))]; rfl
theorem lower_wide (totals : Slice U128) : draw.numbers.lower totals ⦃ r => r.val.length = totals.val.length ∧
    ∀ i < totals.val.length, (r.val[i]!).val = (totals.val[i]!).val % wideP ⦄ := by
  unfold draw.numbers.lower draw.numbers.lower_loop
  refine spec_mono (write_from _ totals.len totals 0 (fun i (v : U128) => v.val = (totals.val[i]!).val % wideP) (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => ⟨l, fun i hi => by simpa using p i (by simpa using hi)⟩
  · rintro i it it' s hi e l g
    have hi : i.val < totals.val.length := by simpa using hi
    rw [Nat.zero_add] at g ⊢
    simp only [draw.numbers.lower_loop.body, e, bind_tc_ok, lift]
    step with Residue.slice_at_spec s i (by omega) as ⟨u, hu⟩
    step with reduce_wide u as ⟨v, hv⟩
    step as ⟨s', hs⟩
    exact ⟨_, _, rfl, by rw [U64.cast_U128_val_eq, hv, hu, g], by rw [hs, Slice.set_val_eq]⟩
  · rintro it it' s e
    simp only [draw.numbers.lower_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem join_strings_spec (totals : Slice U128) (out : Slice U64) (h : totals.val.length ≤ out.val.length) :
    draw.numbers.join_strings totals out ⦃ r => r.val.length = out.val.length ∧
      ∀ i, (r.val[i]!).val = if i < totals.val.length then (totals.val[i]!).val % wideP else (out.val[i]!).val ⦄ := by
  unfold draw.numbers.join_strings draw.numbers.join_strings_loop
  refine spec_mono (write_from _ totals.len out 0 (fun i (v : U64) => v.val = (totals.val[i]!).val % wideP) (by simpa using h) ?_ ?_)
    fun r ⟨l, p, o⟩ => ⟨l, fun i => ?_⟩
  · rintro i it it' s hi e l g
    have hi : i.val < totals.val.length := by simpa using hi
    rw [Nat.zero_add]
    simp only [draw.numbers.join_strings_loop.body, e, bind_tc_ok]
    step with Residue.slice_at_spec totals i hi as ⟨u, hu⟩
    step with reduce_wide u as ⟨v, hv⟩
    step as ⟨s', hs⟩
    exact ⟨_, _, rfl, by rw [hv, hu], by rw [hs, Slice.set_val_eq]⟩
  · rintro it it' s e
    simp only [draw.numbers.join_strings_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
  · split
    · simpa using p i (by simpa)
    · rw [o i (.inr (by simp; omega))]
theorem down_spec (x : Slice U64) : draw.numbers.down x ⦃ r => r.val.length = x.val.length ∧
    ∀ i < x.val.length, (r.val[i]!).val = 2 ^ 41 * ((x.val[i]!).val % wideP) / wideP ⦄ := by
  unfold draw.numbers.down draw.numbers.down_loop
  refine spec_mono (write_from _ x.len x 0 (fun i (v : U64) => v.val = 2 ^ 41 * ((x.val[i]!).val % wideP) / wideP) (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => ⟨l, fun i hi => by simpa using p i (by simpa using hi)⟩
  · rintro i it it' s hi e l g
    have hi : i.val < x.val.length := by simpa using hi
    rw [Nat.zero_add] at g ⊢
    simp only [draw.numbers.down_loop.body, e, bind_tc_ok, lift]
    step with Residue.slice_at_spec s i (by omega) as ⟨u, hu⟩
    have : u.val < 2 ^ 64 := u.hBounds
    step with reduceP_spec (UScalar.cast .U128 u) (by rw [U64.cast_U128_val_eq]; omega) as ⟨v, hv⟩
    step with downP_spec v (hv ▸ Nat.mod_lt _ wideP_pos) as ⟨w, hw⟩
    step as ⟨s', hs⟩
    exact ⟨_, _, rfl, by rw [hw, hv, U64.cast_U128_val_eq, hu, g], by rw [hs, Slice.set_val_eq]⟩
  · rintro it it' s e
    simp only [draw.numbers.down_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl
theorem plane_same {room c d i j : ℕ} (hi : i < room) (hj : j < room) (h : c * room + i = d * room + j) : c = d ∧ i = j := by
  have e : (c * room + i) / room = (d * room + j) / room := by rw [h]
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_comm d, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.div_eq_of_lt hj] at e
  obtain rfl : c = d := by omega
  exact ⟨rfl, by omega⟩
theorem gather_wide_spec (_ : Words64) (M : Usize) (run : Slice U64) (sums : Slice draw.kernels.Total) (room count : Usize) (_ : M.val ≤ 8)
    (h16 : 16 ∣ room.val) (hc : count.val ≤ room.val) (hr : run.val.length = M.val * room.val) (hs : sums.val.length = M.val * (room.val / 16)) :
    draw.numbers.gather_wide M run sums room count ⦃ r => r.val.length = run.val.length ∧ ∀ c < M.val, ∀ i < count.val,
      (r.val[c * room.val + i]!).val = totalAt sums.val[M.val * (i / 16) + c]! (i % 16) % 2 ^ 64 ⦄ := by
  have side : draw.kernels.SIDE.val = 16 := by unfold draw.kernels.SIDE; rfl
  have b1 := run.property
  have b2 := sums.property
  unfold draw.numbers.gather_wide draw.numbers.gather_wide_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = run.val.length ∧ ∀ c < M.val, ∀ i < k,
    (r.val[c * room.val + i]!).val = totalAt sums.val[M.val * (i / 16) + c]! (i % 16) % 2 ^ 64) _ _ _ run (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' s hi e ⟨l, p⟩
    simp only [draw.numbers.gather_wide_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r : Slice U64 => r.val.length = run.val.length ∧ ∀ c < M.val, ∀ j < i.val + 1,
      (r.val[c * room.val + j]!).val = totalAt sums.val[M.val * (j / 16) + c]! (j % 16) % 2 ^ 64) ?_ fun r h => (spec_ok _).2 ⟨_, rfl, h⟩
    unfold draw.numbers.gather_wide_loop0_loop0
    refine index_loop _ (fun d (r : Slice U64) => r.val.length = run.val.length ∧ ∀ c < M.val, ∀ j < i.val + 1, j < i.val ∨ c < d →
      (r.val[c * room.val + j]!).val = totalAt sums.val[M.val * (j / 16) + c]! (j % 16) % 2 ^ 64) _ _ _ s (by simp)
      ⟨l, fun c hc j _ h => p c hc j (by simpa using h)⟩ ?_ ?_
    · rintro c it it' y hc' e ⟨l, p⟩
      have h1 : M.val * (i.val / 16) + M.val ≤ M.val * (room.val / 16) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      have h2 := plane_le (n := room.val) hc'
      simp only [draw.numbers.gather_wide_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨a, ha⟩
      rw [side] at ha
      have : M.val * a.val ≤ Usize.max := by rw [ha]; omega
      step as ⟨a1, ha1⟩
      step as ⟨a2, ha2⟩
      step with Residue.slice_at_spec sums a2 (by rw [ha2, ha1, ha]; omega) as ⟨t, ht⟩
      step as ⟨a3, ha3⟩
      rw [side] at ha3
      step with wideSums_holds.2.2.1 t a3 (by omega) as ⟨v, hv⟩
      step as ⟨a4, ha4⟩
      step as ⟨a5, ha5⟩
      step as ⟨y', hy⟩
      refine ⟨_, rfl, by simp [hy, l], fun d hd j hj h => ?_⟩
      rw [hy, Slice.set_val_eq, table_set _ _ _ _ (by omega), ha5, ha4]
      split
      · rename_i eq
        obtain ⟨rfl, rfl⟩ := plane_same (by omega) (by omega) eq
        rw [hv, ht, ha2, ha1, ha, ha3]
      · rename_i ne
        refine p d hd j hj ?_
        by_contra z
        exact ne (by rw [show d = c.val by omega, show j = i.val by omega])
    · rintro it it' y e ⟨l, p⟩
      simp only [draw.numbers.gather_wide_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, l, fun c hc j hj => p c hc j hj (.inr hc)⟩
  · rintro it it' s e h
    simp only [draw.numbers.gather_wide_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

end Refine.SeedEngine.Batch.Proof.Num
