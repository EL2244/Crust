import Refine.SeedEngine.Proof.Program.Finish.Levels
/-! # The check in one ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c d : Program} {n : ℕ} {whole : Ring}
namespace Rows

theorem last_eq' (W : Words64) (hw : CheckRing whole) (h : Sound d n) (hn : n ≤ 2 ^ 31 + 2 ^ 24) (k : Kept c d)
    (h1 : c.plan.weighed.val ≤ n) {levels : ℕ} (h3 : levels ≤ 66) :
    (do let (mask, self3) ← Program.drawn d .Mask .All whole 1#usize
        let i3 ← c.plan.weighed + word levels
        let i4 ← i3 + 1#usize
        let (a, self4) ← Program.step self3 i4 .Open whole 1#usize c.plan.parties.narrow
        let i5 ← c.plan.weighed + word levels
        let i6 ← i5 + 1#usize
        let (p, self5) ← Program.shown self4 whole 1#usize i6 false
        let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) self5.plan.steps a
        let v := back { s with «public» := some p }
        ok ({ self5 with plan := { self5.plan with steps := v } }, some (mask, a))) =
      ok ((lastMask whole levels d).2, some (lastMask whole levels d).1) ∧
    Sound (lastMask whole levels d).2 (n + 400) ∧ Kept d (lastMask whole levels d).2 := by
  have r : room whole (1#usize).val ≤ 256 := room_whole hw 1
  have a := h.drawn (m := n + 300) (by omega) .Mask .All false (plain_whole hw) (count := 1#usize) (by omega) (by simp)
  have x1 : c.plan.weighed + word levels = ok (word (c.plan.weighed.val + levels)) := by
    rw [add_eq _ _ (by rw [word_val (by omega)]; omega), word_val (by omega)]
  have x2 : word (c.plan.weighed.val + levels) + 1#usize = ok (word (c.plan.weighed.val + levels + 1)) := by
    rw [add_eq _ _ (by rw [word_val (by omega)]; scalar_tac), word_val (by omega)]; rfl
  have e : (word (c.plan.weighed.val + levels + 1)).val = c.plan.weighed.val + levels + 1 := word_val (by omega)
  unfold lastMask
  rw [k.weighed, k.parties]
  refine ⟨?_, a.told (by omega) _ (plain_whole hw) (by show _ + 1 + 2 ≤ _; omega) ⟨by show (word _).val ≤ _; omega, rfl, by simp [bare],
    by simp [bare], rfl⟩, (kept_drawn h ..).trans (kept_told a _ (by show 0 < (word _).val; omega))⟩
  rw [drawn_eq W h _ _ (plain_whole hw) _ ⟨by omega, by simp⟩]
  simp only [bind_tc_ok, x1, x2]
  exact told_code a _ _ _ _ _ fun p _ e => ok (e, some ((drawn .Mask .All whole 1#usize false d).1, p))

theorem node_kept (k : Kept c d) {w : ℕ} (hw : w < c.plan.nodes.val.length) : node d.plan w = node c.plan w := getElem!_prefix k.nodes hw
theorem targets_eq (c : Program) : card (c.plan.parties.preparers ||| c.plan.parties.outsiders) = (allTargets c.plan).length := by
  rw [card, allTargets, listed_length, UScalar.val_or]; rfl
theorem fromBool (p : Prop) [Decidable p] : UScalar.cast_fromBool .Usize (decide p) = word (if p then 1 else 0) := by
  by_cases h : p <;> simp only [h, decide_true, decide_false, if_true, if_false] <;> exact word_eq (by simp)
theorem ne_ring (a b : Ring) : core.cmp.PartialEq.ne.trait_default program.Ring.Insts.CoreCmpPartialEqRing a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, ringEq_eq]

/-- The test whether a check folds on slots. -/
theorem spreads_eq {β : Type} (W : Words64) (h : Sound c n) (k : Kept c d) (small whole : Ring) (B : List ℕ) (hB : B.length ≤ 66)
    (x y : Result β) :
    (do let v ← spread.Program.in_slot d (alloc.vec.Vec.deref (vec ((linesIn c.plan small).map word))) 0#usize
        let v1 ← spread.Program.in_slot d (alloc.vec.Vec.deref (vec ((linesIn c.plan whole).map word))) 0#usize
        let here ← v.len + v1.len
        let b ← alloc.vec.Vec.is_empty Global (vec (B.map word))
        let i7 ← (vec ((linesIn c.plan small).map word)).len + (vec ((linesIn c.plan whole).map word)).len
        if (¬ b) && (here < i7) then x else y) =
      if B ≠ [] ∧ ∃ i ∈ linesIn c.plan small ++ linesIn c.plan whole, Spread.slotAt c.plan i ≠ 0 then x else y := by
  have hL := h.lines_le
  have hn := h.small
  have le (r) : (linesIn c.plan r).length ≤ c.plan.lines.val.length := (List.length_filter_le ..).trans (by simp)
  have e0 : Spread.inSlot d.plan = Spread.inSlot c.plan := by
    funext l s; unfold Spread.inSlot Spread.slotAt line; rw [k.lines]
  have one (r) : spread.Program.in_slot d (alloc.vec.Vec.deref (vec ((linesIn c.plan r).map word))) 0#usize =
      ok (vec ((Spread.inSlot c.plan (linesIn c.plan r) 0).map word)) := by
    have := le r
    rw [inSlot_eq d (linesIn c.plan r) (by omega) (fun i hi => k.lines ▸ List.mem_range.1 (List.mem_filter.1 hi).1) (by rw [k.lines]; omega) _
      (by rw [← vec_val (l := (linesIn c.plan r).map word) (by simp; omega)]; simp [alloc.vec.Vec.deref]), e0]; rfl
  have ln (l : List ℕ) (hl : l.length ≤ c.plan.lines.val.length) : (vec (l.map word)).len.val = l.length := by
    simp [vec_val (l := l.map word) (by simp; omega)]
  have s1 := (inSlot_sub c.plan (linesIn c.plan small) 0).length_le
  have s2 := (inSlot_sub c.plan (linesIn c.plan whole) 0).length_le
  have a1 := le small
  have a2 := le whole
  have vB : (vec (B.map word)).val = [] ↔ B = [] := by rw [vec_val (by simp; omega)]; simp
  simp only [one, bind_tc_ok, empty_eq, vB]
  rw [add_wide W _ _ (by rw [ln _ (by omega), ln _ (by omega)]; omega), add_wide W _ _ (by rw [ln _ a1, ln _ a2]; omega), bind_tc_ok, bind_tc_ok,
    ln _ a1, ln _ a2, ln _ (by omega), ln _ (by omega)]
  refine if_congr ?_ rfl rfl
  have key (l : List ℕ) : (Spread.inSlot c.plan l 0).length < l.length ↔ ∃ i ∈ l, Spread.slotAt c.plan i ≠ 0 := by
    unfold Spread.inSlot; rw [List.length_filter_lt_length_iff_exists]; simp
  simp only [Bool.and_eq_true, decide_eq_true_eq, UScalar.lt_equiv, List.mem_append, or_and_right, exists_or, ← key]
  rw [word_wide W (by omega), word_wide W (by omega)]
  exact and_congr Iff.rfl (by omega)

theorem check_with (W : Words64) {small : Ring} {levels : ℕ} (hw : CheckRing whole) (h : Sound c n) (hn : n ≤ 2 ^ 31 + 2 ^ 23)
    (h1 : c.plan.weighed.val ≤ n) (h3 : levels ≤ 66) (B : List ℕ) (hB : ∀ x ∈ B, 2 ≤ x ∧ x ≤ 8) (h2 : B.length ≤ 66) (S : Bool)
    (flat : ¬ (B ≠ [] ∧ ∃ i ∈ linesIn c.plan small ++ linesIn c.plan whole, Spread.slotAt c.plan i ≠ 0)) :
    Program.add_check c whole (vec ((linesIn c.plan small).map word), vec ((linesIn c.plan whole).map word), vec (B.map word), S)
      (word levels) = ok (checkWith small whole B S levels c) ∧ Sound (checkWith small whole B S levels c) (n + 2 ^ 20) ∧
      Kept c (checkWith small whole B S levels c) := by
  obtain ⟨a1, a2, a3⟩ := levels_eq W hw h hn h1 _ hB h2
  have hL := h.lines_le
  have l1 : (linesIn c.plan small).length ≤ c.plan.lines.val.length := (List.length_filter_le ..).trans (by simp)
  have l2 : (linesIn c.plan whole).length ≤ c.plan.lines.val.length := (List.length_filter_le ..).trans (by simp)
  unfold Program.add_check checkWith
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, count_eq, cast_card, targets_eq, a1]
  rw [spreads_eq W h a3 small whole B h2, if_neg flat]
  clear flat
  generalize linesIn c.plan small = A at *
  generalize linesIn c.plan whole = A' at *
  generalize B.zipIdx.mapM (fun b => level whole b.1 b.2) c = places at *
  have vB : (vec (B.map word)).val = [] ↔ B = [] := by rw [vec_val (by simp; omega)]; simp
  simp only [bind_tc_ok, empty_eq, vB]
  obtain ⟨last, e1, e2, b1, b2⟩ : ∃ last : Option (Wire × Place) × Program,
      (if B = [] then (none, places.2) else (some (lastMask whole levels places.2).1, (lastMask whole levels places.2).2)) = last ∧
      (if decide (B = []) = true then ok (places.2, none) else _) = ok (last.2, last.1) ∧ Sound last.2 (n + 244600) ∧ Kept c last.2 := by
    obtain ⟨x, y, z⟩ := last_eq' W hw a2 (by omega) a3 (by omega) h3
    by_cases hb : B = []
    · exact ⟨_, if_pos hb, if_pos (decide_eq_true hb), a2.mono (by omega) (by omega), a3⟩
    · exact ⟨_, if_neg hb, (if_neg (by simpa using hb)).trans x, y, a3.trans z⟩
  rw [e1]
  refine (fun x => ⟨(congrArg (· >>= _) e2).trans x.1, x.2⟩) (?_ : _ ∧ _)
  generalize hR : (if B ≠ [] then 2 else if A ++ A' = [] then 0 else 1) = rows
  have r2 : rows ≤ 2 := by rw [← hR]; split_ifs <;> omega
  have e3 : (if decide (B = []) = true then (do
      let i5 ← (vec (A.map word)).len + (vec (A'.map word)).len
      ok (UScalar.cast_fromBool .Usize (decide (i5 > 0#usize)))) else ok 2#usize : Result Usize) = ok (word rows) := by
    rw [← hR]
    by_cases hb : B = []
    · have v1 : (vec (A.map word)).len.val = A.length := by simp [vec_val (l := A.map word) (by simp; omega)]
      have v2 : (vec (A'.map word)).len.val = A'.length := by simp [vec_val (l := A'.map word) (by simp; omega)]
      rw [if_pos (decide_eq_true hb), if_neg (not_not.2 hb), add_wide W _ _ (by omega), bind_tc_ok, fromBool, v1, v2]
      have : word (A.length + A'.length) > 0#usize ↔ ¬ A ++ A' = [] := by
        rw [gt_iff_lt, UScalar.lt_equiv, word_wide W (by omega), ← List.length_eq_zero_iff, List.length_append]
        show 0 < _ ↔ _
        omega
      simp only [this, ite_not]
    · rw [if_neg (by simpa using hb), if_pos hb]; exact congrArg ok (word_eq rfl)
  have sp : (∃ t ∈ last.2.plan.ties.val, ∃ w ∈ t.val, 0 < (node last.2.plan w.val).slot.val) ↔
      ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val := by
    rw [b2.ties]
    refine exists_congr fun t => and_congr_right fun ht => exists_congr fun w => and_congr_right fun hw' => ?_
    obtain ⟨u, hu, lt⟩ := h.ties t ht
    obtain rfl : w = u := by simpa [hu] using hw'
    rw [node_kept b2 lt]
  generalize hT : (rows + if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = tested
  have t3 : tested ≤ 3 := by rw [← hT]; split_ifs <;> omega
  have e4 : word rows + word (if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) = ok (word tested) := by
    have : (if whole = .F ∧ c.plan.ties.val ≠ [] then 1 else 0) ≤ 1 := by split <;> omega
    rw [add_eq _ _ (by rw [word_val (by omega), word_val (by omega)]; omega), word_val (by omega), word_val (by omega), hT]
  have et : (word tested).val = tested := word_val (by omega)
  simp only [bind_tc_ok, Std.uncurry_apply_pair]
  rw [e3]
  simp only [bind_tc_ok, linked_eq b1, Std.uncurry_apply_pair, sp]
  simp only [b2.ties, fromBool, e4, bind_tc_ok]
  by_cases t0 : tested = 0
  · rw [if_neg (show ¬ word tested > 0#usize by scalar_tac), if_pos t0]
    exact ⟨rfl, b1.mono (by omega) (by omega), b2⟩
  rw [if_pos (show word tested > 0#usize by scalar_tac), if_neg t0]
  have tl : (allTargets c.plan).length ≤ 32 := listed_le _
  have eg : (word (allTargets c.plan).length).val = (allTargets c.plan).length := word_val (by omega)
  have tc : tested * (allTargets c.plan).length ≤ 96 := (Nat.mul_le_mul t3 tl).trans (by norm_num)
  have ec : (word (tested * (allTargets c.plan).length)).val = tested * (allTargets c.plan).length := word_val (by omega)
  have rm := room_whole hw (tested * (allTargets c.plan).length)
  have hv := h.terms
  have s1 : 1 ≤ c.plan.terms.slots.val ∧ c.plan.terms.slots.val ≤ 16 := by unfold Valid at hv; omega
  have d1 := b1.drawn (m := n + 270000) (by omega) .Blind .All false (plain_whole hw) (count := word (tested * (allTargets c.plan).length))
    (by rw [ec]; omega) (by omega)
  have d2 := b2.trans (kept_drawn b1 .Blind .All whole (word (tested * (allTargets c.plan).length)))
  have d3 : 0 < (drawn .Blind .All whole (word (tested * (allTargets c.plan).length)) false last.2).2.plan.regions.val.length := by
    have := b1.regions_le
    have := spot_le (c := last.2) .Blind .All whole
    have := grown_length (c := last.2) .Blind .All whole (word (tested * (allTargets c.plan).length))
    rw [drawn_regions, vec_val (by omega)]
    omega
  unfold blinded
  rw [mul_wide W _ _ (by rw [et, eg]; omega), bind_tc_ok, et, eg, drawn_eq W b1 _ _ (plain_whole hw) _ ⟨by rw [ec]; omega, by omega⟩]
  generalize drawn .Blind .All whole (word (tested * (allTargets c.plan).length)) false last.2 = bl at *
  have e5 : bl.2.plan.regions.len - 1#usize = ok (word (bl.2.plan.regions.val.length - 1)) := by
    rw [sub_eq _ _ (by scalar_tac)]; simp
  have d4 := d1.regions_le
  have e6 (x : Bool) : (if word rows = 1#usize then (if decide (whole ≠ .Six) = true then (if decide (whole ≠ .Large6) = true then ok true
      else ok x) else ok x) else ok x : Result Bool) = ok (decide (rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6) || x) := by
    have : (word rows).val = rows := word_val (by omega)
    by_cases r : rows = 1
    · rw [if_pos (by scalar_tac)]; by_cases s : whole = .Six <;> by_cases l6 : whole = .Large6 <;> simp [r, s, l6]
    · rw [if_neg (by scalar_tac)]; simp [r]
  obtain ⟨top, e7, e8⟩ : ∃ top : Usize, (if decide (rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val) = true then ok (bl.2.plan.terms, bl.2.plan.terms.slots) else ok (bl.2.plan.terms, 1#usize) :
      Result _) = ok (bl.2.plan.terms, top) ∧ top.val = 1 + 
      if (rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val) then c.plan.terms.slots.val - 1 else 0 := by
    by_cases f : (rows = 1 ∧ whole ≠ .Six ∧ whole ≠ .Large6 ∨ whole = .F ∧ ∃ t ∈ c.plan.ties.val, ∃ w ∈ t.val, 0 < (node c.plan w.val).slot.val)
    · exact ⟨_, if_pos (decide_eq_true f), by rw [if_pos f, d2.terms]; omega⟩
    · exact ⟨_, if_neg (by simpa using f), by rw [if_neg f]; rfl⟩
  obtain ⟨f1, f2, f3⟩ := further_eq W hw d1 (by omega) (word (allTargets c.plan).length) (word tested) top
    (word (bl.2.plan.regions.val.length - 1)) _ (by rw [et, eg]; omega) (by rw [d2.terms]; split <;> omega) e8
    (by rw [word_val (by omega)]; omega)
  rw [et, eg] at f1 f2 f3
  have f4 := (Nat.succ_le_succ f2.lengths.2.2.2.2).trans_lt (show n + 270000 + 395200 + 1 < 2 ^ 32 by omega)
  simp only [bind_tc_ok, uncurry_eq, e5, ne_ring, e6, ← Bool.decide_or, e7, f1, push_eq _ _ f4]
  have k := d2.trans f3
  have f5 := f2.mono (m := n + 2 ^ 20) (by omega) (by omega)
  refine ⟨by rw [new_eq], ⟨f5.small, f5.terms, f5.modes, f5.slot, ⟨f5.lengths.1, f5.lengths.2.1, f5.lengths.2.2.1, f5.lengths.2.2.2.1, ?_⟩, f5.sums,
    f5.nodes, f5.publics, f5.steps, f5.lines, f5.ties, f5.numbers, f5.factors, f5.regions, f5.stars, f5.wide, f5.picks, f5.kind⟩,
    k.weighed, k.parties, k.terms, k.ties, k.nodes, k.late, k.lines, k.refused, k.steps⟩
  have := f2.lengths.2.2.2.2
  show (snoc _ _).val.length ≤ _
  rw [snoc_val _ f4, List.length_append, List.length_singleton]; omega

end Rows

end Refine.SeedEngine.Batch.Build.Code
