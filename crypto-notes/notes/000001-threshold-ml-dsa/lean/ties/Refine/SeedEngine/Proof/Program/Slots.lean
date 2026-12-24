import Refine.SeedEngine.Proof.Program.Finish.Small
import Refine.SeedEngine.Statement.Spread
/-! # Lines by slot, and the tests on slots, parts and coverings -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Spread (inSlot slotAt fitSlots fitCovering Taken)

theorem inSlot_sub (P : Plan) (l : List ℕ) (s : ℕ) : (inSlot P l s).Sublist l := List.filter_sublist
theorem inSlot_eq (c : Program) (l : List ℕ) (hl : l.length + 1 < 2 ^ 32) (hm : ∀ i ∈ l, i < c.plan.lines.val.length)
    (hL : c.plan.lines.val.length < 2 ^ 32) (v : Slice Usize) (hv : v.val = l.map word) (s : Usize) :
    spread.Program.in_slot c v s = ok (vec ((inSlot c.plan l s.val).map word)) := by
  unfold spread.Program.in_slot spread.Program.in_slot_loop
  have lv : v.len.val = l.length := by simp [hv]
  refine range_eq _ (fun k => vec ((inSlot c.plan (l.take k) s.val).map word)) _ _ _ _ (by simp) (by simp [inSlot, new_eq]) ?_ ?_
  · intro i it it' _ hi e
    rw [lv] at hi
    have m := hm _ (List.getElem_mem hi)
    have a : v.val[i.val]! = word l[i.val] := by simp [hv, hi]
    have b : (word l[i.val]).val = l[i.val] := word_val (by omega)
    have le : (inSlot c.plan (l.take i.val) s.val).length ≤ i.val := ((inSlot_sub ..).length_le).trans (by simp)
    have vv : (vec ((inSlot c.plan (l.take i.val) s.val).map word)).val = _ := vec_val (by simp; omega)
    have li : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Line) c.plan.lines (word l[i.val]) = ok (line c.plan l[i.val]) := by
      rw [idx _ _ (by omega), b]; rfl
    simp only [spread.Program.in_slot_loop.body, e, bind_tc_ok, uncurry_eq, sidx v i (by simp [hv, hi]), a, li, lift]
    rw [List.take_succ_eq_append_getElem hi]
    have u : core.option.Option.unwrap_or (line c.plan l[i.val]).slot 0#usize = (line c.plan l[i.val]).slot.getD 0#usize := by
      cases (line c.plan l[i.val]).slot <;> rfl
    rw [u]
    by_cases h : slotAt c.plan l[i.val] = s.val
    · rw [if_pos (UScalar.eq_of_val_eq h), push_eq _ _ (by rw [vv]; simp; omega), bind_tc_ok, snoc, vv]
      simp [inSlot, List.filter_append, h, -List.take_append_getElem]
    · rw [if_neg fun x => h (congrArg (·.val) x)]
      simp [inSlot, List.filter_append, h, -List.take_append_getElem]
  · intro it it' e
    simp only [spread.Program.in_slot_loop.body, e, bind_tc_ok, uncurry_eq, lv, List.take_length]

theorem fitSlots_eq (c : Program) : spread.Program.fit_slots c = ok (fitSlots c) := by
  unfold spread.Program.fit_slots fitSlots
  simp only [empty_eq, bind_tc_ok, need_eq, need_need]
  refine congrArg ok (need_congr _ ?_)
  have : c.plan.terms.slots > 1#usize ↔ 1 < c.plan.terms.slots.val := by rw [gt_iff_lt, UScalar.lt_equiv]; rfl
  show _ ∧ (decide (¬ (c.hides && c.follows) = true)) = true ↔ _
  cases c.hides <;> cases c.follows <;> cases c.plan.parties.folds <;> simp [this, imp_iff_not_or]
theorem taken_eq (x : Node) : runs.taken x = ok (decide (Taken x)) := by
  unfold runs.taken Taken
  cases x.op <;> simp [UScalar.eq_equiv (x := x.known)]
theorem fitCovering_eq (c : Program) : covering.Program.fit_covering c = ok (fitCovering c) := by
  have l0 : covering.Program.fit_covering_loop0 ⟨0#usize, c.plan.regions.len⟩ c.plan.regions false =
      ok (decide (∃ G ∈ c.plan.regions.val, G.family ≠ .All)) := by
    unfold covering.Program.fit_covering_loop0
    refine range_eq _ (fun k => decide (∃ G ∈ c.plan.regions.val.take k, G.family ≠ .All)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' _ hi e
      have hi : i.val < c.plan.regions.val.length := by simpa using hi
      simp only [covering.Program.fit_covering_loop0.body, e, bind_tc_ok, uncurry_eq, idx _ _ hi, exists_take hi,
        core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, familyEq_eq]
      simp
    · intro it it' e
      simp [covering.Program.fit_covering_loop0.body, e]
  have l1 (b : Bool) : covering.Program.fit_covering_loop1 ⟨0#usize, c.plan.nodes.len⟩ c.plan.nodes b =
      ok (b || decide (∃ x ∈ c.plan.nodes.val, ¬ Taken x)) := by
    unfold covering.Program.fit_covering_loop1
    refine range_eq _ (fun k => b || decide (∃ x ∈ c.plan.nodes.val.take k, ¬ Taken x)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro i it it' _ hi e
      have hi : i.val < c.plan.nodes.val.length := by simpa using hi
      simp only [covering.Program.fit_covering_loop1.body, e, bind_tc_ok, uncurry_eq, idx _ _ hi, exists_take hi, taken_eq]
      simp [Bool.or_assoc]
    · intro it it' e
      simp [covering.Program.fit_covering_loop1.body, e]
  unfold covering.Program.fit_covering fitCovering
  simp only [l0, l1, bind_tc_ok, need_eq]
  refine congrArg ok (need_congr _ ?_)
  cases c.plan.covered <;> simp
theorem fitCovering_none {c : Program} (h : c.plan.covered = false) : covering.Program.fit_covering c = ok c := by
  rw [fitCovering_eq, fitCovering, need_true _ (by simp [h])]
theorem fitSlots_none {c : Program} (h : c.hides = false) (hf : c.plan.terms.slots.val = 1 ∨ c.plan.parties.folds = false) :
    spread.Program.fit_slots c = ok c := by
  rw [fitSlots_eq, fitSlots, need_true _ ⟨fun x => by rcases hf with a | a <;> simp [a] at x, by simp [h]⟩]
theorem cutRounds_none {c : Program} (h : c.hides = false) (w : Usize) : parts.Program.cut_rounds c w = ok c := by
  unfold parts.Program.cut_rounds parts.Program.cut_rounds_loop
  simp only [h, Bool.false_eq_true, if_false, bind_tc_ok, uncurry_eq]
  refine range_eq _ (fun _ => c) _ _ _ _ le_rfl (by rw [← h]) (fun i _ _ _ hi => absurd hi (by simp)) fun it it' e => ?_
  simp [parts.Program.cut_rounds_loop.body, e]
/-- The greatest counts, from those of each slot. -/
theorem mostInSlots_eq (c : Program) (v : Slice Usize) (small whole : Ring) (pack : Usize) (g w : ℕ → ℕ)
    (hb : ∀ s < c.plan.terms.slots.val, g s < 2 ^ 32 ∧ w s < 2 ^ 32)
    (h : ∀ s : Usize, s.val < c.plan.terms.slots.val → ∃ x a b, spread.Program.in_slot c v s = ok x ∧
      Program.sorted c (alloc.vec.Vec.deref x) small whole pack = ok (a, b, word (g s.val), word (w s.val))) :
    spread.Program.most_in_slots c v (small, whole) pack =
      ok (word (most ((List.range c.plan.terms.slots.val).map g)), word (most ((List.range c.plan.terms.slots.val).map w))) := by
  have key (f : ℕ → ℕ) (k : ℕ) : most ((List.range (k + 1)).map f) = max (most ((List.range k).map f)) (f k) := by
    rw [List.range_succ, List.map_append]
    induction (List.range k).map f with
    | nil => simp [most]
    | cons x l ih => simp only [most, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, max_assoc]
  have lt (f : ℕ → ℕ) (k : ℕ) (hf : ∀ s < k, f s < 2 ^ 32) : most ((List.range k).map f) < 2 ^ 32 := by
    induction k with
    | zero => simp [most]
    | succ k ih => rw [key]; exact max_lt (ih fun s hs => hf s (by omega)) (hf k (by omega))
  unfold spread.Program.most_in_slots spread.Program.most_in_slots_loop
  simp only [uncurry_eq]
  refine range_eq _ (fun k => (word (most ((List.range k).map g)), word (most ((List.range k).map w)))) _ _ _ _ (by simp)
    (Prod.ext (word_eq rfl) (word_eq rfl)) ?_ ?_
  · intro i it it' _ hi e
    obtain ⟨x, a, b, e1, e2⟩ := h i hi
    simp only [spread.Program.most_in_slots_loop.body, e, bind_tc_ok, uncurry_eq, e1, e2, larger_eq, key,
      word_val (lt g i.val fun s hs => (hb s (by omega)).1), word_val (lt w i.val fun s hs => (hb s (by omega)).2),
      word_val (hb _ hi).1, word_val (hb _ hi).2]
  · intro it it' e
    simp only [spread.Program.most_in_slots_loop.body, e, bind_tc_ok, uncurry_eq]

end Refine.SeedEngine.Batch.Build.Code
