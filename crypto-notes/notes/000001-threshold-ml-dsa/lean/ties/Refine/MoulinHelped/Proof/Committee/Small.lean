import Refine.MoulinHelped.Proof.Select.Signers
import Refine.MoulinHelped.Proof.Task.Read
open MoulinHelped
/-! # committee.rs of helped Moulin: the small calls -/
noncomputable section
namespace Refine.Helped.Own
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority Refine.Helped.Code
variable {G : Setup} (X : Tables)
attribute [-simp] List.ofFn_succ

theorem version_eq : bytes moulin_helped.committee.VERSION.val = text "moulin-h-1" := by unfold moulin_helped.committee.VERSION; decide
theorem ours_eq (c : committee.Committee) : moulin_helped.committee.ours c = ok (decide (Ours c)) := by
  simp only [moulin_helped.committee.ours, committee.Committee.impl.form, bind_tc_ok, vec_eq, version_eq, Ours]
  congr
theorem held_spec : moulin_helped.tags.HELD ⦃ r => nats r.val = [5912, 2608] ⦄ := by
  unfold moulin_helped.tags.HELD committee.SHARE suite.D suite.DQ
  simp only [Steer.LEN_L_eq, bind_tc_ok]
  step*
  simp [Array.make, nats]; omega
theorem whole_spec (s : committee.Share) (h : 1 < s.public.committee.bytes.val.length) :
    moulin_helped.committee.whole s ⦃ b => b = true ↔ WholeShare s ⦄ := by
  have := usize_big
  unfold moulin_helped.committee.whole WholeShare
  simp only [Moulin.secret_deref, bind_tc_ok, ours_eq, decide_eq_true_eq]
  split
  swap
  · simp [*]
  refine spec_bind held_spec fun a ha => spec_bind (Pₘ := fun b : Bool => b = true ↔ s.mod_p.val.length = 5912 ∧ s.mod_q.val.length = 2608) ?_ fun b hb => ?_
  · have q (u : Array Usize 2#usize) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqUsize u a =
        core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize u.to_slice a.to_slice := by
      simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
    rw [q]
    refine spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize _ _ fun x y => by simp) fun b e => e.trans ?_
    obtain ⟨x, y, exy⟩ := List.length_eq_two.1 a.property
    simp only [exy, nats, List.map_cons, List.map_nil, List.cons.injEq, and_true] at ha
    simp [Slice.eq_iff, exy, Array.make, UScalar.eq_equiv, ha]
  split
  swap
  · rw [spec_ok]; tauto
  refine spec_bind (n_raw _ h) fun n hn => ?_
  have : n.val < 256 := hn ▸ Fin.isLt _
  unfold committee.KEY
  step as ⟨m, hm⟩
  have e : alloc.vec.Vec.len s.pair_keys = m ↔ s.pair_keys.val.length = 64 * n.val := by rw [UScalar.eq_equiv, hm]; simp
  rw [decide_eq_true_eq, e, hn]; tauto
theorem ShareIs.whole (hG : Laid G) {s : committee.Share} {j : Party G} {key y x} (h : ShareIs X s j key y x) :
    WholeShare s ∧ 1 < s.public.committee.bytes.val.length := by
  have c := h.shared.2.1.indexed hG
  refine ⟨⟨c.form.2.2.2.1, by simpa using congrArg List.length h.modP, by simpa using congrArg List.length h.modQ, ?_⟩, by rw [c.length]; omega⟩
  rw [c.eq, c.head.2.1, ← bytes_length, h.keys]
  simp [List.length_flatMap, h.sized, Nat.mul_comm]
theorem place_in (g : group.Group) (i : U8) : prepare.place_of g i ⦃ r => (r.val < g.old.val.length ↔ i ∈ g.old.val) ⦄ := by
  unfold prepare.place_of prepare.place_of_loop
  refine index_loop _ (fun k (p : Usize) => p.val < g.old.val.length ↔ i ∈ g.old.val.take k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' p hk e J
    have hk : k.val < g.old.val.length := by simpa using hk
    simp only [prepare.place_of_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    split <;> refine (spec_ok _).2 ⟨_, rfl, ?_⟩ <;> rw [List.take_succ_eq_append_getElem hk, List.mem_append, ← hx]
    · simp [hk, ‹x = i›]
    · simp [J, Ne.symm ‹¬ x = i›]
  · intro it it' p e J
    simp only [prepare.place_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩
theorem guard_spec (a s : Usize) (ha : a.val ≤ 255) (hs : s.val ≤ 128) :
    moulin_helped.deposit.guard_counts a s ⦃ r => nats r.val = [4 + 1284 * a.val, 1536 + (8 + 8 * s.val) * a.val] ⦄ := by
  have := usize_big
  have : (8 + 8 * s.val) * a.val ≤ 1032 * 255 := Nat.mul_le_mul (by omega) ha
  unfold moulin_helped.deposit.guard_counts moulin_helped.deposit.GUARD
  simp only [Steer.LEN_L_eq, Steer.LEN_K_eq, bind_tc_ok]
  step as ⟨g, eg⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  refine spec_bind (Usize.mul_spec (x := i4) (y := a) (by rw [e4, e3]; omega)) fun i5 e5 => ?_
  rw [e4, e3] at e5
  step as ⟨i7, e7⟩
  simp [Array.make, nats, *]
/-- The places of the signers and of the least other parties. -/
theorem holders_spec (set signers : Slice U8) (w : Usize) (hs : set.val.length ≤ 128) (ht : signers.val.length ≤ 128) :
    moulin_helped.committee.holders set signers w ⦃ r => nats r.val = (List.range set.val.length).filter fun i =>
      set.val.getD i 0#u8 ∈ signers.val ∨ signers.val.length + (set.val.take i).countP (· ∉ signers.val) < w.val ⦄ := by
  have := usize_big
  unfold moulin_helped.committee.holders moulin_helped.committee.holders_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize × Usize) => (nats r.1.val = (List.range k).filter fun i =>
      set.val.getD i 0#u8 ∈ signers.val ∨ signers.val.length + (set.val.take i).countP (· ∉ signers.val) < w.val) ∧
      r.2.val = min ((set.val.take k).countP (· ∉ signers.val)) (w.val - signers.val.length)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · rintro k it it' ⟨pl, o⟩ hk e ⟨J, c⟩
    dsimp only at J c
    have hk : k.val < set.val.length := by simpa using hk
    have lp : pl.val.length ≤ k.val := by simpa [nats] using (congrArg List.length J).trans_le (List.length_filter_le ..)
    have lc : (set.val.take k.val).countP (· ∉ signers.val) ≤ k.val := List.countP_le_length.trans (by simp)
    simp only [moulin_helped.committee.holders_loop.body, e, bind_tc_ok]
    step as ⟨x, hx⟩
    have gx : set.val.getD k.val 0#u8 = x := by simp [hx, hk]
    refine spec_bind (Plan.listed_spec signers x) fun b hb => ?_
    simp only [List.range_succ, List.filter_append, List.take_succ_eq_append_getElem hk, List.countP_append, ← hx, ← J, List.filter_singleton, gx]
    split
    · have m : x ∈ signers.val := by simpa [hb] using ‹b = true›
      step as ⟨p', ep⟩
      simp [nats, ep, m, c]
    · have m : x ∉ signers.val := by simpa [hb] using ‹¬ b = true›
      step as ⟨i3, e3⟩
      split
      · step as ⟨p', ep⟩
        step as ⟨o', eo⟩
        have : signers.val.length + (set.val.take k.val).countP (· ∉ signers.val) < w.val := by scalar_tac
        refine ⟨_, rfl, by simp only [m, this, false_or, decide_true, cond_true]; simp [nats, ep], ?_⟩
        simp only [List.countP_singleton, m, not_false_eq_true, decide_true, if_true]; omega
      · have : ¬ signers.val.length + (set.val.take k.val).countP (· ∉ signers.val) < w.val := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, by simp only [m, this, false_or, decide_false, cond_false, List.append_nil], ?_⟩
        simp only [List.countP_singleton, m, not_false_eq_true, decide_true, if_true]; omega
  · rintro it it' ⟨pl, o⟩ e ⟨J, -⟩
    simp only [moulin_helped.committee.holders_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using J⟩
theorem mem_take_filter {α : Type} {p : α → Bool} : ∀ {L : List α}, L.Nodup → ∀ i (hi : i < L.length) m, p L[i] →
    (L[i] ∈ (L.filter p).take m ↔ (L.take i).countP p < m)
  | a :: L, _, 0, _, m, h => by cases m <;> simp_all
  | a :: L, nd, i + 1, hi, m, h => by
    have ne : L[i]'(by simpa using hi) ≠ a := fun e => (List.nodup_cons.1 nd).1 (e ▸ List.getElem_mem _)
    have ih := mem_take_filter (p := p) nd.of_cons i (by simpa using hi)
    by_cases c : p a <;> cases m <;> simp_all
/-- The indices of the signers. -/
theorem signers_spec {c : committee.Task} {S key K view y} (hG : Laid G) (h : TaskIs c (.batch S key K : MoulinHelped.Task G) (taskParts X y [] view (.batch S key K : MoulinHelped.Task G))) :
    moulin_helped.committee.signers c ⦃ r => nats r.val = K.signers.sort (· ≤ ·) ⦄ := by
  have e : (owned c.parts.val)[6]? = some (counted (K.signers.sort (· ≤ ·))) := by rw [h.bytes, taskParts]; split <;> rfl
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 e
  have l6 : 6 < c.parts.val.length := by simpa [owned] using l
  unfold moulin_helped.committee.signers
  step as ⟨v, hv⟩
  have e : bytes v.val = counted (K.signers.sort (· ≤ ·)) := by simpa [owned, hv] using e
  have : 1 ≤ v.val.length := by have := congrArg List.length e; simp [counted, le] at this; omega
  step as ⟨s, hs⟩
  rw [to_vec_eq, spec_ok, vec_mk_val, ← nats_bytes, hs, bytes_drop, e, counted]
  refine flat_val fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := mem_image.1 (h.group.sound.task.2.2.1.2.2 ((mem_sort _).1 hx))
  exact (hG.ok.1 j).2.trans_lt (by norm_num)
end Refine.Helped.Own
