import Refine.SeedEngine.Proof.Program.Finish.Small
import Refine.SeedEngine.Proof.Program.Finish.Spreads
/-! # The code of the check -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

/-- The lines, block counts and split of a check ring. -/
def lists (P : Plan) (small whole : Ring) (pack levels : ℕ) : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Bool :=
  (vec ((linesIn P small).map word), vec ((linesIn P whole).map word), vec ((Spread.blocks P small whole pack levels).map word),
    decide (Spread.Splits P small whole pack))
theorem linesOf_eq (W : Words64) (h : Sound c n) {small whole : Ring} {pack : Usize} (hw : CheckRing whole) (hs : small ≠ whole ∧ (small = .Large → pack.val = 1 ∧ whole ≠ .K))
    (hp : 0 < pack.val ∧ pack.val ≤ 256) (levels : Usize) (hl : levels.val < 2 ^ 32) :
    Program.lines_of c (small, whole) pack levels = ok (lists c.plan small whole pack.val levels.val) := by
  have p : Rows.Pair c small whole pack :=
    ⟨⟨by rcases hw with rfl | rfl | ⟨_, rfl, -⟩ | rfl | rfl <;> simp [Binary], hs.1⟩, fun _ _ _ => ⟨fun l => (hs.2 l).1, hp.1⟩⟩
  have b := Rows.counts_le h p
  rw [Rows.linesOf_sorted h p, Rows.eights_at W c hp ⟨b.1.trans_lt h.small, b.2.trans_lt h.small⟩ _ hl, bind_tc_ok]; rfl
theorem linesOf_none (h : Sound c n) {small whole : Ring} (h1 : ¬ RingOk small ∧ ¬ Binary small) (h2 : ¬ RingOk whole ∧ ¬ Binary whole)
    (ne : small ≠ whole) (pack levels : Usize) : Program.lines_of c (small, whole) pack levels = ok (vec [], vec [], vec [], false) := by
  have no : ∀ ring, ¬ RingOk ring ∧ ¬ Binary ring → ∀ L ∈ c.plan.lines.val, ¬ Rows.Alike L.ring ring := fun ring hr L hL e =>
    e.elim (fun e => hr.1 (e ▸ (h.lines L hL).1)) fun e => hr.2 e.2
  have none : ∀ ring, ¬ RingOk ring ∧ ¬ Binary ring → linesIn c.plan ring = [] := fun ring hr =>
    List.filter_eq_nil_iff.2 fun i hi e => no ring hr _ (mem_at (l := c.plan.lines.val) (i := i) (by simpa using hi)) (of_decide_eq_true e :)
  have hk : whole ≠ .K := fun e => h2.1 (e ▸ ok_k)
  have none' (l : List ℕ) (hl : l.Sublist (List.range c.plan.lines.val.length)) (ring) (hr : ¬ RingOk ring ∧ ¬ Binary ring) :
      Spread.linesOf c.plan l ring = [] := List.eq_nil_of_sublist_nil (none ring hr ▸ hl.filter _)
  have zero : Spread.counts c.plan small whole pack.val = (0, 0) := by
    have g (l : List ℕ) (hl : l.Sublist (List.range c.plan.lines.val.length)) : Spread.groupsOf c.plan l small pack.val = 0 ∧ Spread.singlesOf c.plan l small whole pack.val = 0 := by
      simp [Spread.groupsOf, Spread.singlesOf, Spread.productsOf, Spread.starsOf, none' l hl _ h1, none' l hl _ h2]
    unfold Spread.counts
    dsimp only
    split
    · refine Prod.ext (Nat.le_zero.1 (most_le fun x hx => ?_)) (Nat.le_zero.1 (most_le fun x hx => ?_)) <;>
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx
      exacts [(g _ (inSlot_sub ..)).1.le, (g _ (inSlot_sub ..)).2.le]
    · rw [(g _ (.refl _)).1, (g _ (.refl _)).2]
  rw [Rows.linesOf_sorted h ⟨⟨h2.2, ne⟩, fun L hL x => absurd x (no _ h1 L hL)⟩ levels, zero]
  unfold Program.eights
  have z : word 0 = 0#usize := (word_eq (x := 0#usize) rfl).symm
  have a : 0#usize + 0#usize = ok 0#usize := by rw [add_eq _ _ (by simp)]; exact congrArg ok z
  simp only [none _ h1, none _ h2, List.map_nil, List.sum_nil, Std.uncurry_apply_pair, ringEq_eq, Rows.upto_eq _ 8#usize (by simp),
    bind_tc_ok, ite_self, Nat.add_zero, z, a, hk, new_eq]
  cases c.plan.parties.folds <;> simp
/-- The steps of the check change no list of a check. -/
theorem counts_kept {d : Program} (h : Sound c n) (k : Rows.Kept c d) (a b : Ring) (p : ℕ) : Spread.counts d.plan a b p = Spread.counts c.plan a b p := by
  have e0 : line d.plan = line c.plan := by funext i; unfold line; rw [k.lines]
  have e1 (l r) : Spread.linesOf d.plan l r = Spread.linesOf c.plan l r := by unfold Spread.linesOf; rw [e0]
  have e2 (l r q) : Spread.productsOf d.plan l r q = Spread.productsOf c.plan l r q := by unfold Spread.productsOf; rw [e0, e1]
  have e3 (l) (hl : l.Sublist (List.range c.plan.lines.val.length)) : Spread.starsOf d.plan l a = Spread.starsOf c.plan l a := by
    unfold Spread.starsOf; rw [e0, e1]
    refine congrArg List.sum (List.map_congr_left fun i hi => ?_)
    have m : line c.plan i ∈ c.plan.lines.val := mem_at (List.mem_range.1 (hl.subset (List.mem_filter.1 hi).1))
    cases s : (line c.plan i).form.star with
    | none => rfl
    | some x => exact congrArg (·.count.val) (Rows.node_kept k ((h.lines _ m).2.2.2.2.1 x.2.val (mem_reads' (by simp [starWires, s]))))
  have e4 : Spread.inSlot d.plan = Spread.inSlot c.plan := by funext l s; unfold Spread.inSlot Spread.slotAt; rw [e0]
  unfold Spread.counts Spread.groupsOf Spread.singlesOf
  simp only [e2, e4, k.lines, k.terms, e3 _ (.refl _), e3 _ (inSlot_sub ..)]
theorem lists_kept {d : Program} (h : Sound c n) (k : Rows.Kept c d) (a b : Ring) (p l : ℕ) : lists d.plan a b p l = lists c.plan a b p l := by
  have e1 (r) : linesIn d.plan r = linesIn c.plan r := by unfold linesIn line; rw [k.lines]
  have e4 : Spread.Splits d.plan a b p = Spread.Splits c.plan a b p := by unfold Spread.Splits; rw [counts_kept h k, k.parties]
  unfold lists Spread.blocks
  simp only [e1, e4, counts_kept h k, k.parties]
theorem spread_length (P : Plan) (a b : Ring) (k l : ℕ) : (Spread.blocks P a b k l).length ≤ 66 := by
  unfold Spread.blocks; dsimp only
  have m (l n : ℕ) : (cuts 64 l n).length + 1 ≤ 66 ∧ (cuts 64 l n).length + 1 + 1 ≤ 66 := by have := Rows.cuts_length 64 l n; omega
  split_ifs <;> simp only [List.length_cons, List.length_nil, m, Nat.zero_le]
theorem spread_mem (P : Plan) (a b : Ring) (k l : ℕ) : ∀ x ∈ Spread.blocks P a b k l, 2 ≤ x ∧ x ≤ 8 := by
  unfold Spread.blocks; dsimp only
  split_ifs <;> simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true] <;>
    refine ⟨by omega, ?_⟩ <;> first | exact Rows.cuts_mem _ _ _ | exact ⟨by omega, Rows.cuts_mem _ _ _⟩
/-- One check after the steps from c to d. -/
theorem addCheck_eq (W : Words64) {d : Program} {m : ℕ} (small : Ring) {whole : Ring} (pack : ℕ) {levels : ℕ} (hw : CheckRing whole)
    (hc : Sound c n) (h : Sound d m) (k : Rows.Kept c d) (hm : m ≤ 2 ^ 31 + 2 ^ 23) (h1 : c.plan.weighed.val ≤ m) (h3 : levels ≤ 66) :
    Program.add_check d whole (lists c.plan small whole pack (if Binary small then levels else 0)) (word levels) =
      ok (Spread.check small whole pack levels d) ∧ Sound (Spread.check small whole pack levels d) (m + 2 ^ 20) ∧
      Rows.Kept c (Spread.check small whole pack levels d) := by
  rw [← lists_kept hc k]
  unfold Spread.check lists
  dsimp only
  have m1 := spread_mem d.plan small whole pack (if Binary small then levels else 0)
  have m2 := spread_length d.plan small whole pack (if Binary small then levels else 0)
  generalize Spread.blocks d.plan small whole pack (if Binary small then levels else 0) = B at *
  split <;> rename_i x
  · obtain ⟨a, b, e⟩ := Rows.spread_code W (small := small) hw h hm (k.weighed ▸ h1) h3 _ m1 m2 _ x
    exact ⟨a, b, k.trans e⟩
  · obtain ⟨a, b, e⟩ := Rows.check_with W (small := small) hw h hm (k.weighed ▸ h1) h3 _ m1 m2 _ x
    exact ⟨a, b, k.trans e⟩
theorem addCheck_none (h : Sound c n) {ring : Ring} (hr : ring ≠ .F) (most : Usize) :
    Program.add_check c ring (vec [], vec [], vec [], false) most = ok c := by
  have z : (vec ([] : List Usize)).len = 0#usize := UScalar.eq_of_val_eq (by simp)
  have a : 0#usize + 0#usize = ok 0#usize := by rw [add_eq _ _ (by simp)]; exact congrArg ok (word_eq rfl).symm
  have b : UScalar.cast_fromBool .Usize false = 0#usize := UScalar.eq_of_val_eq (by simp)
  have l : ∀ U t, Program.add_check_loop0 ⟨0#usize, 0#usize⟩ c ring (vec []) U t (alloc.vec.Vec.new Place) = ok (c, alloc.vec.Vec.new Place) := by
    intro U t
    unfold Program.add_check_loop0
    refine Rows.loop_done ?_
    show Program.add_check_loop0.body _ _ _ _ _ _ _ = _
    simp only [Program.add_check_loop0.body, next_none 0#usize 0#usize le_rfl, bind_tc_ok, Std.uncurry_apply_pair]
  have s : spread.Program.in_slot c (alloc.vec.Vec.deref (vec [])) 0#usize = ok (vec []) :=
    inSlot_eq c [] (by simp) (by simp) (by have := h.lines_le; have := h.small; omega) _ (by simp [alloc.vec.Vec.deref]) _
  unfold Program.add_check
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, count_eq, z, l, s, Bool.and_false, Bool.false_eq_true, empty_eq, vec_nil, decide_true, if_true, a, linked_eq h, hr, false_and,
    decide_false, gt_iff_lt, lt_self_iff_false, b, if_false]

end Refine.SeedEngine.Batch.Build.Code
