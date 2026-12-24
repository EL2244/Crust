import Refine.SeedEngine.Proof.Full.Finish.Check
/-! # The lines of each ring of a batch -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_nil word_eq)
open Build.Code (Late Short uncurry_eq empty_eq count_eq cast_card word_wide next_none)
open Build.Code.Rows (mapM_loop fromBool all_loop_eq upto_eq)
variable {d e : Program} {m : ℕ} {ring : Ring}

theorem fit_eq (h : Firm c n) (named : Usize) : Program.fit_ring c named = ok c := by
  unfold Program.fit_ring Program.fit_ring_loop
  refine range_eq _ (fun _ => c) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' _ hi e
    have hi : i.val < c.plan.lines.val.length := by simpa using hi
    simp only [Program.fit_ring_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ _ hi]
    rcases (h.lines _ (mem_at hi)).1.served with (r | r | r | r) | r | r <;> rw [r] <;> simp only [bind_tc_ok, need_eq] <;> rw [need_true _ (by simp)]
  · intro it it' e
    simp [Program.fit_ring_loop.body, e]
theorem addCheck_none (h : Firm c n) {ring : Ring} (hr : ring ≠ .F ∧ ring ≠ .P26) (most : Usize) :
    Program.add_check c ring (vec [], vec [], vec [], false) most = ok c := by
  have z : (vec ([] : List Usize)).len = 0#usize := UScalar.eq_of_val_eq (by simp)
  have a : 0#usize + 0#usize = ok 0#usize := by rw [add_eq _ _ (by simp)]; exact congrArg ok (word_eq rfl).symm
  have b : UScalar.cast_fromBool .Usize false = 0#usize := UScalar.eq_of_val_eq (by simp)
  have t (i) : ¬ Tests c.plan ring i := fun x => by have := x.2; split at this <;> simp_all
  have l : ∀ U t, Program.add_check_loop0 ⟨0#usize, 0#usize⟩ c ring (vec []) U t (alloc.vec.Vec.new Place) = ok (c, alloc.vec.Vec.new Place) := by
    intro U t
    unfold Program.add_check_loop0
    refine Build.Code.Rows.loop_done ?_
    show Program.add_check_loop0.body _ _ _ _ _ _ _ = _
    simp only [Program.add_check_loop0.body, next_none 0#usize 0#usize le_rfl, bind_tc_ok, Std.uncurry_apply_pair]
  have i0 : spread.Program.in_slot c (alloc.vec.Vec.deref (vec [])) 0#usize = ok (vec []) :=
    Build.Code.inSlot_eq c [] (by simp) (by simp) (by have := h.lines_le; have := h.small; omega) _ (deref_words [] (by simp)) _
  unfold Program.add_check
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, count_eq, z, l, i0, empty_eq, vec_nil, decide_true, if_true, a, linked_eq h, t, false_and,
    exists_false, decide_false, gt_iff_lt, lt_self_iff_false, b, if_false, Bool.and_false, Bool.false_eq_true]

theorem linesOf_sorted (h : Firm c n) (R : Ring × Ring × ℕ) (pack : Usize) (hp : pack.val = R.2.2) (hR : Served R.1 → R.1 ≠ R.2.1 ∧ 0 < R.2.2)
    (levels : Usize) (fl : Flat c.plan) : Program.lines_of c (R.1, R.2.1) pack levels = (do
      let r ← Program.eights c R.2.1 pack (word (groups c.plan (everyLine c.plan) R), word (singles c.plan (everyLine c.plan) R)) levels
      ok (vec ((linesIn c.plan (everyLine c.plan) R.1).map word), vec ((linesIn c.plan (everyLine c.plan) R.2.1).map word), r.1, r.2)) := by
  have hL := h.lines_le
  have hn := h.small
  have hl : c.plan.lines.len.val = c.plan.lines.val.length := by simp
  have so (l : List ℕ) (sub : l.Sublist (everyLine c.plan)) : Program.sorted c (alloc.vec.Vec.deref (vec (l.map word))) R.1 R.2.1 pack =
      ok (vec ((linesIn c.plan l R.1).map word), vec ((linesIn c.plan l R.2.1).map word), word (groups c.plan l R), word (singles c.plan l R)) ∧
      groups c.plan l R + singles c.plan l R ≤ n := by
    have m : ∀ i ∈ l, i < c.plan.lines.val.length := fun i hi => List.mem_range.1 (sub.subset hi)
    have le : l.length ≤ c.plan.lines.val.length := by simpa [everyLine] using sub.length_le
    have v : nats (alloc.vec.Vec.deref (vec (l.map word))).val = l := by
      rw [deref_words _ (by omega), nats, List.map_map]
      exact (List.map_congr_left fun i hi => word_val (by have := m i hi; omega)).trans (List.map_id _)
    have nd : l.Nodup := sub.nodup List.nodup_range
    have e := sorted_any h (alloc.vec.Vec.deref (vec (l.map word))) ⟨by rwa [v], fun i hi => m _ (v ▸ List.mem_map_of_mem hi)⟩ R pack hp hR
    rw [v] at e
    refine ⟨e, sizes_any h ⟨nd, m⟩ fun i hi => hR (hi ▸ ?_)⟩
    by_cases o : i < c.plan.lines.val.length
    · exact (h.lines _ (Build.Code.mem_at o)).1.served
    · rw [line, getElem!_neg c.plan.lines.val i o]; exact .inl (.inl rfl)
  unfold Program.lines_of
  simp only [Std.uncurry_apply_pair, Build.Code.cap_eq', all_loop_eq c.plan.lines.len (by omega), bind_tc_ok, hl]
  rw [show List.range c.plan.lines.val.length = everyLine c.plan from rfl, (so _ (.refl _)).1]
  simp only [Std.uncurry_apply_pair, bind_tc_ok]
  by_cases s : c.plan.terms.slots > 1#usize
  swap
  · rw [if_neg s, bind_tc_ok]; rfl
  have f : c.plan.parties.folds = false := fl.resolve_right fun x => by have := x.1; scalar_tac
  rw [if_pos s, Build.Code.mostInSlots_eq c (alloc.vec.Vec.deref (vec ((everyLine c.plan).map word))) R.1 R.2.1 pack (fun s => groups c.plan (Spread.inSlot c.plan (everyLine c.plan) s) R)
    (fun s => singles c.plan (Spread.inSlot c.plan (everyLine c.plan) s) R)
    (fun s _ => by have := (so _ (Build.Code.inSlot_sub c.plan _ s)).2; omega)
    fun s _ => ⟨_, _, _, Build.Code.inSlot_eq c (everyLine c.plan) (by simp [everyLine]; omega) (fun _ => List.mem_range.1) (by omega) _
      (deref_words _ (by simp [everyLine]; omega)) s, (so _ (Build.Code.inSlot_sub ..)).1⟩, bind_tc_ok, eights_off f, eights_off f]
  rfl
theorem linesOf_eq (W : Words64) (h : Firm c n) {R : Ring × Ring × ℕ} (hR : R ∈ rings) (pack : Usize) (hp : pack.val = R.2.2)
    (fl : Flat c.plan) : Program.lines_of c (R.1, R.2.1) pack 0#usize = ok (lineLists c.plan R) := by
  rw [word_eq hp, linesOf_sorted h R _ (word_val (by have := (rings_ok hR).2.2.1; omega)) (fun _ => ⟨(rings_ok hR).1, (rings_ok hR).2.1⟩) _ fl,
    eights_eq W h (among := everyLine c.plan) ⟨List.nodup_range, fun _ => List.mem_range.1⟩ hR, bind_tc_ok]; rfl
theorem linesOf_none (h : Firm c n) {small whole : Ring} (h1 : ¬ Served small) (h2 : ¬ Served whole) (fl : Flat c.plan) (pack levels : Usize) :
    Program.lines_of c (small, whole) pack levels = ok (vec [], vec [], vec [], false) := by
  have none : ∀ ring, ¬ Served ring → linesIn c.plan (everyLine c.plan) ring = [] := fun ring hr => by
    refine List.filter_eq_nil_iff.2 fun i hi e => hr ?_
    rw [← of_decide_eq_true e]
    exact (h.lines _ (Build.Code.mem_at (List.mem_range.1 hi))).1.served
  have hk : whole ≠ .K := fun e => h2 (by simp [e, Served, PlainRing])
  rw [linesOf_sorted h (small, whole, pack.val) pack rfl (fun x => absurd x h1) _ fl]
  unfold groups singles Program.eights
  have z : word 0 = 0#usize := (word_eq (x := 0#usize) rfl).symm
  have a : 0#usize + 0#usize = ok 0#usize := by rw [add_eq _ _ (by simp)]; exact congrArg ok z
  simp only [none _ h1, none _ h2, List.map_nil, List.sum_nil, Std.uncurry_apply_pair, ringEq_eq, upto_eq _ 8#usize (by simp),
    bind_tc_ok, Nat.add_zero, z, a, hk, new_eq]
  cases c.plan.parties.folds <;> simp

end Refine.SeedEngine.Batch.Full.Code
