import Refine.SeedEngine.Proof.Full.Finish.Link
import Refine.SeedEngine.Proof.Program.Finish.Folds
import Refine.SeedEngine.Proof.Program.Slots
/-! # The check in one ring of a batch -/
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

/-- Keep, with the same lines. -/
def Still (c d : Program) (m : ℕ) : Prop := Keep c d m ∧ d.plan.lines = c.plan.lines
theorem Still.trans (h : Still c d n) (h' : Still d e m) : Still c e m := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
theorem Still.mono (h : Still c d n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 22) : Still c d m := ⟨h.1.mono hm hs, h.2⟩
theorem whole_served (hw : Whole ring) : Served ring := by rcases hw with rfl | rfl | rfl <;> simp [Served, PlainRing]
theorem room_whole (hw : Whole ring) (k : ℕ) : room ring k ≤ 26 * k := by
  rcases hw with rfl | rfl | rfl <;> simp [room, Build.room] <;> omega

theorem level_still (hw : Whole ring) (h : Firm c n) (hn : n + 400 < 2 ^ 32 - 2 ^ 22) (U : U32) {b r : ℕ} (hb : b ≤ 8) (hr : 0 < r ∧ r ≤ n + 400) :
    Still c (level ring U b r c).2 (n + 400) := by
  have e1 : (word r).val = r := word_val (by omega)
  have e2 : (word (2 * b - 2)).val = 2 * b - 2 := word_val (by omega)
  have := room_whole hw (2 * b - 2)
  exact ⟨(keep_masked h hn (word r) .Kept (word (2 * b - 2)) U .All 0#u32 (whole_served hw).wire (by rw [e2]; omega) (by rw [e1]; omega)).1,
    (masked_same ..).2.2.2.2.2.2.2⟩
theorem batchLevels_eq (W : Words64) (hw : Whole ring) (h : Firm c n) (hn : n ≤ 2 ^ 31 + 2 ^ 22) (U : U32) (w : Usize) (h1 : w.val ≤ n)
    (B : List ℕ) (hB : ∀ b ∈ B, 2 ≤ b ∧ b ≤ 8) (hl : B.length ≤ 66) : let r := levels ring U B w.val c
    Program.add_check_loop0 ⟨0#usize, (vec (B.map word)).len⟩ c ring (vec (B.map word)) U w (alloc.vec.Vec.new Place) = ok (r.2, vec r.1) ∧
      Still c r.2 (n + 26400) := by
  have hv : (vec (B.map word)).val = B.map word := vec_val (by simp; omega)
  unfold Program.add_check_loop0 levels
  refine (fun (x : _ ∧ Still c _ (n + 400 * B.zipIdx.length)) => ⟨x.1, x.2.mono (by simp; omega) (by omega)⟩)
    (mapM_loop (fun b : ℕ × ℕ => level ring U b.1 (w.val + 1 + b.2)) B.zipIdx _ (fun k d => Still c d (n + 400 * k)) _ _ c (by simp [hv])
      (by simp; omega) ⟨.refl h, rfl⟩ ?_ ?_ ?_)
  · rintro k hk d a
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx]
    exact a.trans ((level_still hw a.1.firm (by omega) U (hB _ (List.getElem_mem hk)).2 (r := w.val + 1 + (0 + k)) (by omega)).mono
      (by omega) (by omega))
  · rintro k hk i it it' d v hi e a hp
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx]
    have hi : i.val = k := by simpa using hi
    obtain ⟨b1, b2⟩ := hB _ (List.getElem_mem hk)
    have x1 : w + 1#usize = ok (word (w.val + 1)) := add_eq _ _ (by scalar_tac)
    have x2 : word (w.val + 1) + i = ok (word (w.val + 1 + k)) := by
      rw [add_eq _ _ (by rw [word_val (by omega)]; omega), word_val (by omega), hi]
    have x3 : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) (vec (B.map word)) i = ok (word B[k]) := by
      rw [idx _ _ (by simp [hv, hi, hk]), hv, hi]; simp [hk]
    have x4 : 2#usize * word B[k] = ok (word (2 * B[k])) := by
      rw [mul_wide W _ _ (by rw [word_val (by omega)]; scalar_tac), word_val (by omega)]; rfl
    have x5 : word (2 * B[k]) - 2#usize = ok (word (2 * B[k] - 2)) := by
      rw [sub_eq _ _ (by rw [word_val (by omega)]; scalar_tac), word_val (by omega)]; rfl
    have := room_whole hw (2 * B[k] - 2)
    have x6 := masked_eq W a.1.firm (word (w.val + 1 + k)) .Kept (whole_served hw).wire (word (2 * B[k] - 2)) U .All 0#u32
      (by rw [word_val (by omega)]; omega) fun _ => .inl rfl
    show Program.add_check_loop0.body _ _ _ _ it d v = _
    simp only [Program.add_check_loop0.body, e, bind_tc_ok, x1, x2, x3, x4, x5,
      step_eq' (c := d) (by have := a.1.firm.steps_le; omega) a.1.firm.forced, uncurry_eq, Build.addStep_fst, x6, push_eq _ _ hp, level, Nat.zero_add]
  · intro it it' d v e
    show Program.add_check_loop0.body _ _ _ _ it d v = _
    simp only [Program.add_check_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]

theorem further_eq (W : Words64) (hw : Whole ring) (h : Firm c n) (hn : n ≤ 2 ^ 31 + 2 ^ 23) (targets tested top first : Usize)
    (slots : ℕ) (hc : tested.val * targets.val ≤ 96) (hs : slots < 16) (ht : top.val = 1 + slots)
    (hf : first.val < c.plan.regions.val.length) :
    let r := (List.range' 1 slots).mapM (m := Makes) (fun s => apart .Blind ring (word (tested.val * targets.val)) (word s) (some first)) c
    Program.add_check_loop1 ⟨1#usize, top⟩ c ring targets tested first (alloc.vec.Vec.new Wire) = ok (r.2, vec r.1) ∧
      Still c r.2 (n + 41600) := by
  have ec : (word (tested.val * targets.val)).val = tested.val * targets.val := word_val (by omega)
  have := room_whole hw (tested.val * targets.val)
  unfold Program.add_check_loop1
  refine (fun (x : _ ∧ Still c _ (n + 2600 * (List.range' 1 slots).length) ∧ _) => ⟨x.1, x.2.1.mono (by simp; omega) (by omega)⟩)
    (mapM_loop (fun s => apart .Blind ring (word (tested.val * targets.val)) (word s) (some first)) (List.range' 1 slots) _
      (fun k d => Still c d (n + 2600 * k) ∧ first.val < d.plan.regions.val.length) _ _ c (by simp [ht])
      (by simp; omega) ⟨⟨.refl h, rfl⟩, hf⟩ ?_ ?_ ?_)
  · rintro k hk d ⟨a, g⟩
    rw [List.length_range'] at hk
    have := a.1.firm.regions_le
    refine ⟨a.trans ⟨keep_apart a.1.firm (by omega) _ (whole_served hw).wire (by rw [ec]; omega) ?_ (by simpa using g), rfl⟩, ?_⟩
    · rw [word_val (by simp; omega)]; simp; omega
    · show _ < (snoc d.plan.regions _).val.length
      rw [snoc_val _ (by omega)]; simp; omega
  · rintro k hk i it it' d v hi e ⟨a, g⟩ hp
    have hi : i = word (List.range' 1 slots)[k] := word_eq (by simpa using hi)
    show Program.add_check_loop1.body _ _ _ _ it d v = _
    simp only [Program.add_check_loop1.body, e, bind_tc_ok, mul_wide W tested targets (by omega),
      apart_eq W a.1.firm .Blind (whole_served hw).wire _ _ _ (show (word (tested.val * targets.val)).val < 2 ^ 32 by omega), uncurry_eq,
      push_eq _ _ hp, ← hi]
  · intro it it' d v e
    show Program.add_check_loop1.body _ _ _ _ it d v = _
    simp only [Program.add_check_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]

theorem lastMask_eq (W : Words64) (hw : Whole ring) (h : Firm d n) (hn : n ≤ 2 ^ 31 + 2 ^ 23) (U : U32) (w : Usize) (h1 : w.val ≤ n)
    {k : ℕ} (h3 : k ≤ 66) (B : List ℕ) :
    (if decide (B = []) = true then ok (d, none) else do
        let (mask, self3) ← Program.drawn d .Mask .All ring 1#usize
        let i3 ← w + word k
        let i4 ← i3 + 1#usize
        let (a, self4) ← Program.step self3 i4 .Open ring 1#usize U
        let i5 ← w + word k
        let i6 ← i5 + 1#usize
        let (p, self5) ← Program.shown self4 ring 1#usize i6 false
        let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) self5.plan.steps a
        let v := back { s with «public» := some p }
        ok ({ self5 with plan := { self5.plan with steps := v } }, some (mask, a))) =
      ok ((lastMask ring U B (w.val + k + 1) d).2, (lastMask ring U B (w.val + k + 1) d).1) ∧
    Still d (lastMask ring U B (w.val + k + 1) d).2 (n + 100) := by
  unfold lastMask
  by_cases hb : B = []
  · rw [if_pos (decide_eq_true hb), if_pos hb]
    exact ⟨rfl, (Keep.refl h).mono (by omega) (by omega), rfl⟩
  rw [if_neg (by simpa using hb), if_neg hb]
  have r : room ring (1#usize).val ≤ 26 := room_whole hw 1
  have a := keep_drawn h (m := n + 30) (by omega) .Mask .All (whole_served hw).wire (count := 1#usize) (by simp at r ⊢; omega)
  have x1 : w + word k = ok (word (w.val + k)) := by
    rw [add_eq _ _ (by rw [word_val (by omega)]; omega), word_val (by omega)]
  have x2 : word (w.val + k) + 1#usize = ok (word (w.val + k + 1)) := by
    rw [add_eq _ _ (by rw [word_val (by omega)]; scalar_tac), word_val (by omega)]; rfl
  have e : (word (w.val + k + 1)).val = w.val + k + 1 := word_val (by omega)
  refine ⟨?_, a.trans (keep_told a.firm (by omega) _ (by show _ + 1 + 2 ≤ _; omega) ⟨by show (word _).val ≤ _; omega, by simp [bare], rfl⟩
    (by show 0 < (word _).val; omega) ⟨(whole_served hw).wire, rfl⟩), rfl⟩
  rw [drawn_eq W h _ _ (whole_served hw).wire _ ⟨by omega, by simp⟩ fun _ => .inl rfl]
  simp only [bind_tc_ok, x1, x2]
  exact told_code a.firm _ _ _ _ _ fun p _ e => ok (e, some ((drawn .Mask .All ring 1#usize false d).1, p))

theorem ne_large (hw : Whole ring) : core.cmp.PartialEq.ne.trait_default program.Ring.Insts.CoreCmpPartialEqRing ring .Large6 = ok true := by
  rcases hw with rfl | rfl | rfl <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, ringEq_eq]
theorem ne_six (hw : Whole ring) : core.cmp.PartialEq.ne.trait_default program.Ring.Insts.CoreCmpPartialEqRing ring .Six = ok true := by
  rcases hw with rfl | rfl | rfl <;> simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, ringEq_eq]
theorem drawn_regions (h : c.plan.regions.val.length + 1 < 2 ^ 32) (u : Use) (family : Family) (ring : Ring) (count : Usize) (b : Bool) :
    0 < (drawn u family ring count b c).2.plan.regions.val.length := by
  dsimp only [drawn, drawnIn, addNodes, Build.need]
  rw [slotsOf_zero, vec_val] <;> rw [List.length_mapIdx] <;> split <;>
    (try simp only [List.tail_cons, List.map_nil, List.length_append, List.length_singleton]) <;> omega
theorem tests_congr (k : Keep c d m) (h : Firm c n) (ring : Ring) (i : ℕ) : (Tests d.plan ring i ↔ Tests c.plan ring i) ∧
    (i < c.plan.ties.val.length → ((∃ w ∈ sides d.plan i, 0 < (node d.plan w).slot.val) ↔ ∃ w ∈ sides c.plan i, 0 < (node c.plan w).slot.val)) := by
  have s : sides d.plan i = sides c.plan i := by unfold sides; rw [k.ties]
  refine ⟨?_, fun hi => ?_⟩
  · unfold Tests
    rw [k.ties]
    refine and_congr_right fun hi => ?_
    have : ShortTie d.plan i ↔ ShortTie c.plan i := by
      unfold ShortTie
      rw [s]
      exact exists_congr fun w => and_congr_right fun hw => by rw [(k.node ((h.ties i hi).2 w (List.mem_of_mem_head? hw))).2]
    rw [propext this]
  · rw [s]
    exact exists_congr fun w => and_congr_right fun hw => by rw [(k.node ((h.ties i hi).2 w hw)).2]
/-- What the check in one ring leaves as it was. -/
structure Rest (c d : Program) (m : ℕ) : Prop where
  firm : Firm d m
  parties : d.plan.parties = c.plan.parties
  weighed : d.plan.weighed = c.plan.weighed
  lines : d.plan.lines = c.plan.lines
  late : Late c → Late d
  terms : d.plan.terms = c.plan.terms
  steps : c.plan.steps.val <+: d.plan.steps.val
theorem Still.rest (h : Still c d m) : Rest c d m := ⟨h.1.firm, h.1.parties, h.1.weighed, h.2, h.1.late, h.1.terms, h.1.steps⟩
theorem firm_folds (h : Firm d n) (hm : n + 1 < 2 ^ 32 - 2 ^ 22) (f : Folds) : Firm { d with plan.folds := snoc d.plan.folds f } (n + 1) := by
  have h' := h.mono (Nat.le_succ n) hm
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h'.lengths
  have := h.lengths.2.2.2.2.1
  exact { h' with lengths := ⟨a1, a2, a3, a4, by show (snoc _ _).val.length ≤ _; rw [snoc_val _ (by omega)]; simpa using this, a6⟩
                  extra := fun F e => nomatch h.plain.symm.trans e }
/-- The lines, block counts and split of a check ring. -/
def lineLists (P : Plan) (R : Ring × Ring × ℕ) : alloc.vec.Vec Usize × alloc.vec.Vec Usize × alloc.vec.Vec Usize × Bool :=
  (vec ((linesIn P (everyLine P) R.1).map word), vec ((linesIn P (everyLine P) R.2.1).map word), vec ((eights P (everyLine P) R).map word),
    decide (Splits P (everyLine P) R))
theorem batchLines_le (P : Plan) (r : Ring) : (linesIn P (everyLine P) r).length ≤ P.lines.val.length :=
  (List.length_filter_le ..).trans (by simp [everyLine])

/-- No check folds, or all lines lie in the one slot. -/
def Flat (P : Plan) : Prop := P.parties.folds = false ∨ P.terms.slots.val = 1 ∧ ∀ L ∈ P.lines.val, ∀ s ∈ L.slot, s.val = 0
theorem deref_words (l : List ℕ) (h : l.length < 2 ^ 32) : (alloc.vec.Vec.deref (vec (l.map word))).val = l.map word := by
  rw [← vec_val (l := l.map word) (by simpa using h)]; simp [alloc.vec.Vec.deref]
/-- The lines of a ring in slot 0, in a program with the lines of c. -/
theorem first_slot (h : Firm c n) (e : d.plan.lines = c.plan.lines) (r : Ring) : ∃ A : List ℕ,
    spread.Program.in_slot d (alloc.vec.Vec.deref (vec ((linesIn c.plan (everyLine c.plan) r).map word))) 0#usize = ok (vec (A.map word)) ∧
    A.length ≤ c.plan.lines.val.length ∧
    ((∀ L ∈ c.plan.lines.val, ∀ s ∈ L.slot, s.val = 0) → A = linesIn c.plan (everyLine c.plan) r) := by
  have hL := h.lines_le
  have hn := h.small
  have l1 := batchLines_le c.plan r
  have m : ∀ i ∈ linesIn c.plan (everyLine c.plan) r, i < c.plan.lines.val.length := fun i hi => List.mem_range.1 (List.mem_of_mem_filter hi)
  refine ⟨_, Build.Code.inSlot_eq d _ (by omega) (by rwa [e]) (by rw [e]; omega) _ (deref_words _ (by omega)) _,
    (Build.Code.inSlot_sub ..).length_le.trans l1, fun z => List.filter_eq_self.2 fun i hi => decide_eq_true ?_⟩
  have y := z _ (Build.Code.mem_at (m i hi))
  unfold Spread.slotAt line
  rw [e]
  cases x : (c.plan.lines.val[i]!).slot with
  | none => rfl
  | some s => exact y s x
theorem eights_off (hf : c.plan.parties.folds = false) (ring : Ring) (pack a b levels : Usize) :
    Program.eights c ring pack (a, b) levels = ok (vec [], false) := by
  unfold Program.eights
  simp [Std.uncurry_apply_pair, ringEq_eq, upto_eq _ 8#usize (by simp), hf, new_eq]

theorem addCheck_eq (W : Words64) {R : Ring × Ring × ℕ} (hR : R ∈ rings) {k : ℕ} (h : Firm c n) (hn : n ≤ 2 ^ 31 + 2 ^ 22)
    (h1 : c.plan.weighed.val ≤ n) (h3 : k ≤ 66) (fl : Flat c.plan) :
    Program.add_check c R.2.1 (lineLists c.plan R) (word k) = ok (check k c R) ∧ Rest c (check k c R) (n + 2 ^ 17) := by
  have hw := (rings_ok hR).2.2.2.2.2
  obtain ⟨h2, hB⟩ := eights_small c.plan (everyLine c.plan) R
  obtain ⟨a1, a2⟩ := batchLevels_eq W hw h hn c.plan.parties.wide _ h1 _ hB h2
  have hL := h.lines_le
  have l1 := batchLines_le c.plan R.1
  have l2 := batchLines_le c.plan R.2.1
  obtain ⟨X, x1, x2, x3⟩ := first_slot h a2.2 R.1
  obtain ⟨Y, y1, y2, y3⟩ := first_slot h a2.2 R.2.1
  have off : eights c.plan (everyLine c.plan) R ≠ [] → X = linesIn c.plan (everyLine c.plan) R.1 ∧ Y = linesIn c.plan (everyLine c.plan) R.2.1 :=
    fun x => fl.elim (fun f => absurd (by rw [eights, if_neg fun u => by simp [f] at u]) x) fun f => ⟨x3 f.2, y3 f.2⟩
  clear x3 y3
  unfold Program.add_check check lineLists
  dsimp only
  generalize eights c.plan (everyLine c.plan) R = B at *
  generalize linesIn c.plan (everyLine c.plan) R.1 = A at *
  generalize linesIn c.plan (everyLine c.plan) R.2.1 = A' at *
  generalize R.2.1 = whole at *
  generalize levels whole c.plan.parties.wide B c.plan.weighed.val c = places at *
  have vB : (vec (B.map word)).val = [] ↔ B = [] := by rw [vec_val (by simp; omega)]; simp
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, count_eq, cast_card, Build.Code.Rows.targets_eq, a1, empty_eq, vB, x1, y1]
  have ln (l : List ℕ) (hl : l.length ≤ c.plan.lines.val.length) : (vec (l.map word)).len.val = l.length := by
    simp [vec_val (l := l.map word) (by simp; omega)]
  rw [add_wide W _ _ (by rw [ln _ x2, ln _ y2]; omega), bind_tc_ok, add_wide W _ _ (by rw [ln _ l1, ln _ l2]; omega), bind_tc_ok,
    if_neg (by
      by_cases hb : B = []
      · simp [hb]
      · obtain ⟨rfl, rfl⟩ := off hb; simp)]
  obtain ⟨e2, b1⟩ := lastMask_eq W hw a2.1.firm (by omega) c.plan.parties.narrow c.plan.weighed (by omega) h3 B
  have b2 := a2.trans b1
  generalize lastMask whole c.plan.parties.narrow B (c.plan.weighed.val + k + 1) places.2 = last at *
  refine (fun x => ⟨(congrArg (· >>= _) e2).trans x.1, x.2⟩) (?_ : _ ∧ _)
  generalize hr : (if B ≠ [] then 2 else if A ++ A' = [] then 0 else 1) = rows
  have r2 : rows ≤ 2 := by rw [← hr]; split_ifs <;> omega
  have e3 : (if decide (B = []) = true then ok (UScalar.cast_fromBool .Usize
      (decide (word ((vec (A.map word)).len.val + (vec (A'.map word)).len.val) > 0#usize))) else ok 2#usize : Result Usize) = ok (word rows) := by
    rw [← hr]
    by_cases hb : B = []
    · have v1 : (vec (A.map word)).len.val = A.length := by simp [vec_val (l := A.map word) (by simp; omega)]
      have v2 : (vec (A'.map word)).len.val = A'.length := by simp [vec_val (l := A'.map word) (by simp; omega)]
      rw [if_pos (decide_eq_true hb), if_neg (not_not.2 hb), fromBool, v1, v2]
      have : word (A.length + A'.length) > 0#usize ↔ ¬ A ++ A' = [] := by
        rw [gt_iff_lt, UScalar.lt_equiv, word_wide W (by omega), ← List.length_eq_zero_iff, List.length_append]
        show 0 < _ ↔ _
        omega
      simp only [this, ite_not]
    · rw [if_neg (by simpa using hb), if_pos hb]; exact congrArg ok (word_eq rfl)
  have s0 : (∃ i, Tests last.2.plan whole i) ↔ ∃ i, Tests c.plan whole i := exists_congr fun i => (tests_congr b2.1 h whole i).1
  have sp : (∃ i, Tests last.2.plan whole i ∧ ∃ w ∈ sides last.2.plan i, 0 < (node last.2.plan w).slot.val) ↔
      ∃ i, Tests c.plan whole i ∧ ∃ w ∈ sides c.plan i, 0 < (node c.plan w).slot.val := exists_congr fun i => by
    rw [(tests_congr b2.1 h whole i).1]
    exact and_congr_right fun t => (tests_congr b2.1 h whole i).2 t.1
  generalize (∃ i, Tests c.plan whole i ∧ ∃ w ∈ sides c.plan i, 0 < (node c.plan w).slot.val) = far at *
  generalize hT : (rows + if ∃ i, Tests c.plan whole i then 1 else 0) = tested
  have t3 : tested ≤ 3 := by rw [← hT]; split_ifs <;> omega
  have e4 : word rows + word (if ∃ i, Tests c.plan whole i then 1 else 0) = ok (word tested) := by
    have : (if ∃ i, Tests c.plan whole i then 1 else 0) ≤ 1 := by split <;> omega
    rw [add_eq _ _ (by rw [word_val (by omega), word_val (by omega)]; omega), word_val (by omega), word_val (by omega), hT]
  have et : (word tested).val = tested := word_val (by omega)
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  rw [e3]
  simp only [bind_tc_ok, linked_eq b2.1.firm, Std.uncurry_apply_pair, sp, s0]
  simp only [fromBool, e4, bind_tc_ok]
  by_cases t0 : tested = 0
  · rw [if_neg (show ¬ word tested > 0#usize by scalar_tac), if_pos t0]
    exact ⟨rfl, (b2.mono (by omega) (by omega)).rest⟩
  rw [if_pos (show word tested > 0#usize by scalar_tac), if_neg t0]
  have tl : (allTargets c.plan).length ≤ 32 := listed_le _
  have eg : (word (allTargets c.plan).length).val = (allTargets c.plan).length := word_val (by omega)
  have tc : tested * (allTargets c.plan).length ≤ 96 := (Nat.mul_le_mul t3 tl).trans (by norm_num)
  have ec : (word (tested * (allTargets c.plan).length)).val = tested * (allTargets c.plan).length := word_val (by omega)
  have rm := room_whole hw (tested * (allTargets c.plan).length)
  have hv := h.terms
  have s1 : 1 ≤ c.plan.terms.slots.val ∧ c.plan.terms.slots.val ≤ 16 := by unfold Valid at hv; omega
  have d2 : Still c _ _ := b2.trans ⟨keep_drawn b2.1.firm (m := n + 30000) (by omega) .Blind .All (whole_served hw).wire
    (count := word (tested * (allTargets c.plan).length)) (by rw [ec]; omega), rfl⟩
  have d3 := drawn_regions (c := last.2) (by have := b2.1.firm.regions_le; omega) .Blind .All whole (word (tested * (allTargets c.plan).length)) false
  rw [mul_wide W _ _ (by rw [et, eg]; omega), bind_tc_ok, et, eg,
    drawn_eq W b2.1.firm _ _ (whole_served hw).wire _ ⟨by rw [ec]; omega, by omega⟩ fun _ => .inl rfl]
  generalize drawn .Blind .All whole (word (tested * (allTargets c.plan).length)) false last.2 = bl at *
  have e5 : bl.2.plan.regions.len - 1#usize = ok (word (bl.2.plan.regions.val.length - 1)) := by
    rw [sub_eq _ _ (by scalar_tac)]; simp
  have d4 := d2.1.firm.regions_le
  have e6 : (if word rows = 1#usize then ok true else ok (decide far) : Result Bool) = ok (decide (rows = 1 ∨ far)) := by
    have : (word rows).val = rows := word_val (by omega)
    by_cases r : rows = 1
    · rw [if_pos (by scalar_tac)]; simp [r]
    · rw [if_neg (by scalar_tac)]; simp [r]
  obtain ⟨top, e7, e8⟩ : ∃ top : Usize, (if decide (rows = 1 ∨ far) = true then ok (bl.2.plan.terms, bl.2.plan.terms.slots)
      else ok (bl.2.plan.terms, 1#usize) : Result _) = ok (bl.2.plan.terms, top) ∧
      top.val = 1 + if (rows = 1 ∨ far) then c.plan.terms.slots.val - 1 else 0 := by
    by_cases f : rows = 1 ∨ far
    · exact ⟨_, if_pos (decide_eq_true f), by rw [if_pos f, d2.1.terms]; omega⟩
    · exact ⟨_, if_neg (by simpa using f), by rw [if_neg f]; rfl⟩
  obtain ⟨f1, f2⟩ := further_eq W hw d2.1.firm (by omega) (word (allTargets c.plan).length) (word tested) top
    (word (bl.2.plan.regions.val.length - 1)) _ (by rw [et, eg]; omega) (by split <;> omega) e8 (by rw [word_val (by omega)]; omega)
  rw [et, eg] at f1 f2
  have f4 := (Nat.succ_le_succ f2.1.firm.lengths.2.2.2.2.1).trans_lt (show n + 30000 + 41600 + 1 < 2 ^ 32 by omega)
  simp only [bind_tc_ok, uncurry_eq, e5, ne_six hw, ne_large hw, if_true, e6, e7, f1, push_eq _ _ f4]
  have k := d2.trans f2
  exact ⟨by rw [new_eq Alone], (firm_folds k.1.firm (by omega) _).mono (by omega) (by omega), k.1.parties, k.1.weighed, k.2, k.1.late, k.1.terms, k.1.steps⟩
theorem Rest.flat (r : Rest c d m) (f : Flat c.plan) : Flat d.plan := by unfold Flat; rwa [r.parties, r.terms, r.lines]
theorem mapM_refused {α β : Type} (f : α → Makes β) (hf : ∀ x d, d.refused = true → (f x d).2.refused = true) :
    ∀ (l : List α) d, d.refused = true → (l.mapM (m := Makes) f d).2.refused = true
  | [], _, h => h
  | x :: l, d, h => by rw [List.mapM_cons]; exact mapM_refused f hf l _ (hf x d h)
theorem check_refused (k : ℕ) (R) (h : c.refused = true) : (check k c R).refused = true := by
  have dr (u y r x a b) (d : Program) (h : d.refused = true) : (drawnIn u y r x a b d).2.refused = true := by simp [drawnIn, addNodes, h]
  have h1 (l) := mapM_refused (fun b : ℕ × ℕ => level R.2.1 c.plan.parties.wide b.1 (c.plan.weighed.val + 1 + b.2))
    (fun _ d e => by simp [level, masked, maskedIn, addStep, addNodes, addShown, dr _ _ _ _ _ _ d e]) l c h
  have h2 (l r) (d : Program) (e : d.refused = true) : (lastMask R.2.1 c.plan.parties.narrow l r d).2.refused = true := by
    unfold lastMask; split
    · exact e
    · simp [Build.told_eq, addStep, addShown, drawn, dr _ _ _ _ _ _ d e]
  unfold check
  dsimp only
  refine iteInduction (motive := fun x : Program => x.refused = true) (fun _ => ?_) fun _ => ?_
  · exact h2 _ _ _ (h1 _)
  · exact mapM_refused _ (fun _ d e => by simp [apart, addNode, e]) _ _ (dr _ _ _ _ _ _ _ (h2 _ _ _ (h1 _)))

end Refine.SeedEngine.Batch.Full.Code
