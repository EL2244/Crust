import Refine.SeedEngine.Proof.After.Kinds
/-! # extends decides Extends, and the calls on the Verdict of a round -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.After
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof

theorem same_lines_spec (new old : Slice Line) (h : old.val.length ≤ new.val.length) : runs.same_lines new old ⦃ b => (b = true ↔
    old.val.map (fun l => { l with rule := 0#u64 }) <+: new.val.map fun l => { l with rule := 0#u64 }) ⦄ := by
  unfold runs.same_lines runs.same_lines_loop
  refine spec_mono (all_loop _ (fun j => (new.val[j]?).map (fun l : Line => ({ l with rule := 0#u64 } : Line)) =
    (old.val[j]?).map fun l : Line => { l with rule := 0#u64 }) _ _ _ (by simp) ?_ ?_) fun b hb => by simpa [← prefix_iff _ h] using hb
  · intro i it it' x _ hi e
    have hi : i.val < old.val.length := by simpa using hi
    simp only [runs.same_lines_loop.body, e, bind_tc_ok, same_line_eq]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega), ha, hb]
    simp only [Bool.and_eq_true, is_true, Option.map_some, Option.some.injEq]
  · intro it it' x e; simp [runs.same_lines_loop.body, e]

theorem same_checks_spec (new old : Slice runs.Checked) (h : old.val.length ≤ new.val.length) : runs.same_checks new old ⦃ b => (b = true ↔
    old.val.map (fun l => { l with rule := 0#u64 }) <+: new.val.map fun l => { l with rule := 0#u64 }) ⦄ := by
  unfold runs.same_checks runs.same_checks_loop
  refine spec_mono (all_loop _ (fun j => (new.val[j]?).map (fun l : runs.Checked => ({ l with rule := 0#u64 } : runs.Checked)) =
    (old.val[j]?).map fun l : runs.Checked => { l with rule := 0#u64 }) _ _ _ (by simp) ?_ ?_) fun b hb => by simpa [← prefix_iff _ h] using hb
  · intro i it it' x _ hi e
    have hi : i.val < old.val.length := by simpa using hi
    simp only [runs.same_checks_loop.body, e, bind_tc_ok, same_check_eq]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega), ha, hb]
    simp only [Bool.and_eq_true, is_true, Option.map_some, Option.some.injEq]
  · intro it it' x e; simp [runs.same_checks_loop.body, e]

theorem weighed_from_spec (l : Slice Folds) (d : Usize) : runs.weighed_from l d ⦃ b => (b = true ↔ ∀ f ∈ l.val, d.val ≤ f.weighed.val) ⦄ := by
  unfold runs.weighed_from runs.weighed_from_loop
  refine spec_mono (all_loop _ (fun j => ∀ f ∈ l.val[j]?, d.val ≤ f.weighed.val) _ _ _ (by simp) ?_ ?_) fun b hb => by
    rw [hb, ← List.drop_zero (l := l.val), ← drop_iff]; simp
  · intro i it it' x _ hi e
    have hi : i.val < l.val.length := by simpa using hi
    simp only [runs.weighed_from_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    exact ⟨_, rfl, by simp [hi, ha]⟩
  · intro it it' x e; simp [runs.weighed_from_loop.body, e]

theorem in_time_spec (n : Node) (d : Usize) : runs.in_time n d ⦃ b => (b = true ↔ (n.op = .Given → d.val ≤ n.ready.val)) ⦄ := by
  unfold runs.in_time
  split
  · rename_i h; simpa using fun _ => h
  · rename_i h
    have h : ¬ d.val ≤ n.ready.val := by simpa using h
    cases n.op <;> simp [h]

theorem head_is {T : Type} {i : core.cmp.PartialEq T T} (h : ∀ a b, i.ne a b = ok (!is (a = b))) (new old : alloc.vec.Vec T)
    (hl : old.val.length ≤ new.val.length) {β : Type} (f : Bool → Result β) (post : β → Prop)
    (g : f (is (old.val <+: new.val)) ⦃ post ⦄) : (do
      let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice T) new { «end» := old.len }
      let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) old ()
      let b ← core.slice.cmp.PartialEqSlice.eq i s t
      f b) ⦃ post ⦄ := by
  step as ⟨s, hs⟩
  rw [show alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) old () = ok old.slice from rfl, bind_tc_ok, slice_is h,
    bind_tc_ok]
  convert g using 3
  rw [List.prefix_iff_eq_take, eq_comm]
  simp_all [List.slice]
  rfl

theorem extending_holds : Extending := by
  intro new old d
  unfold runs.Plan.extends runs.Plan.covers
  simp only [terms_eq, parties_eq, bind_tc_ok]
  split
  · rename_i c
    simp only [Bool.and_eq_true, is_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val] at c
    obtain ⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5, c6⟩, c7, c8⟩, c9, c10⟩, c11⟩ := c
    have key : runs.Plan.begins_with new old ⦃ b => (b = true ↔ old.nodes.val <+: new.nodes.val ∧ old.steps.val <+: new.steps.val ∧
        old.publics.val <+: new.publics.val ∧ old.regions.val <+: new.regions.val ∧ bareLines old <+: bareLines new ∧
        bareChecks old <+: bareChecks new) ⦄ := by
      unfold runs.Plan.begins_with
      refine head_is (fun a b => by simp [node_eq]) _ _ c5 _ _ (head_is (fun a b => by simp [step_eq]) _ _ c7 _ _
        (head_is (fun a b => by simp [shown_eq]) _ _ c6 _ _ (head_is (fun a b => by simp [region_eq]) _ _ c9 _ _ ?_)))
      step with same_lines_spec new.lines.deref old.lines.deref (by simpa [deref_val] using c11) as ⟨b3, h3⟩
      step with same_checks_spec new.checks.deref old.checks.deref (by simpa [deref_val] using c8) as ⟨b4, h4⟩
      simp only [Bool.and_eq_true, is_true, h3, h4, and_assoc, bareLines, bareChecks, deref_val]
    step with key as ⟨b, hb⟩
    split
    · rename_i e
      refine spec_bind (extends_firm_spec new old d) fun b2 k2 => ite_spec (fun e2 => spec_bind (extends_seals_spec new old) fun b3 k3 =>
        ite_spec (fun e3 => ?_) fun e3 => (spec_ok _).2 ⟨nofun, fun c => absurd (k3.2 c.kinds.2) e3⟩) fun e2 =>
        (spec_ok _).2 ⟨nofun, fun c => absurd (k2.2 c.kinds.1) e2⟩
      have l0 : ∀ g, runs.Plan.extends_loop0 ⟨old.steps.len, new.steps.len⟩ new.steps d g ⦃ r => (r = true ↔ g = true ∧
          ∀ s ∈ new.steps.val.drop old.steps.val.length, d.val < s.round.val) ⦄ := fun g => by
        unfold runs.Plan.extends_loop0
        refine spec_mono (all_loop _ (fun j => ∀ s ∈ new.steps.val[j]?, d.val < s.round.val) _ _ _ c7 ?_ ?_) fun b hb => by
          rw [hb, ← drop_iff]; simp
        · intro i it it' x _ hi e
          have hi : i.val < new.steps.val.length := by simpa using hi
          simp only [runs.Plan.extends_loop0.body, e, bind_tc_ok]
          step as ⟨a, ha⟩
          exact ⟨_, rfl, by simp [hi, ha]⟩
        · intro it it' x e; simp [runs.Plan.extends_loop0.body, e]
      have l1 : ∀ g, runs.Plan.extends_loop1 ⟨old.nodes.len, new.nodes.len⟩ new.nodes d g ⦃ r => (r = true ↔ g = true ∧
          ∀ n ∈ new.nodes.val.drop old.nodes.val.length, n.op = .Given → d.val ≤ n.ready.val) ⦄ := fun g => by
        unfold runs.Plan.extends_loop1
        refine spec_mono (all_loop _ (fun j => ∀ n ∈ new.nodes.val[j]?, n.op = .Given → d.val ≤ n.ready.val) _ _ _ c5 ?_ ?_) fun b hb => by
          rw [hb, ← drop_iff]; simp
        · intro i it it' x _ hi e
          have hi : i.val < new.nodes.val.length := by simpa using hi
          simp only [runs.Plan.extends_loop1.body, e, bind_tc_ok]
          step as ⟨a, ha⟩
          step with in_time_spec as ⟨b, hb⟩
          exact ⟨_, rfl, by simp [hi, ha, hb]⟩
        · intro it it' x e; simp [runs.Plan.extends_loop1.body, e]
      have l2 : ∀ g, runs.Plan.extends_loop2 ⟨old.publics.len, new.publics.len⟩ new.publics d g ⦃ r => (r = true ↔ g = true ∧
          ∀ s ∈ new.publics.val.drop old.publics.val.length, d.val ≤ s.ready.val) ⦄ := fun g => by
        unfold runs.Plan.extends_loop2
        refine spec_mono (all_loop _ (fun j => ∀ s ∈ new.publics.val[j]?, d.val ≤ s.ready.val) _ _ _ c6 ?_ ?_) fun b hb => by
          rw [hb, ← drop_iff]; simp
        · intro i it it' x _ hi e
          have hi : i.val < new.publics.val.length := by simpa using hi
          simp only [runs.Plan.extends_loop2.body, e, bind_tc_ok]
          step as ⟨a, ha⟩
          exact ⟨_, rfl, by simp [hi, ha]⟩
        · intro it it' x e; simp [runs.Plan.extends_loop2.body, e]
      have l3 : ∀ g, runs.Plan.extends_loop3 ⟨old.checks.len, new.checks.len⟩ new.checks d g ⦃ r => (r = true ↔ g = true ∧
          ∀ c ∈ new.checks.val.drop old.checks.val.length, ∀ f ∈ c.folds.val, d.val ≤ f.weighed.val) ⦄ := fun g => by
        unfold runs.Plan.extends_loop3
        refine spec_mono (all_loop _ (fun j => ∀ c ∈ new.checks.val[j]?, ∀ f ∈ c.folds.val, d.val ≤ f.weighed.val) _ _ _ c8 ?_ ?_)
          fun b hb => by
          rw [hb, ← drop_iff]; simp
        · intro i it it' x _ hi e
          have hi : i.val < new.checks.val.length := by simpa using hi
          simp only [runs.Plan.extends_loop3.body, e, bind_tc_ok]
          step as ⟨a, ha⟩
          step with weighed_from_spec as ⟨b, hb⟩
          exact ⟨_, rfl, by simp [hi, ha, hb, alloc.vec.Vec.deref]⟩
        · intro it it' x e; simp [runs.Plan.extends_loop3.body, e]
      step with l0 as ⟨g0, h0⟩
      step with l1 as ⟨g1, h1⟩
      step with l2 as ⟨g2, h2⟩
      refine spec_mono (l3 g2) fun g3 h3 => ?_
      rw [h3, h2, h1, h0]
      exact ⟨fun c => ⟨⟨c1, c2, c3, c4, c10⟩, hb.1 e, c.1.1.1, c.1.1.2, c.1.2, c.2, k2.1 e2, k3.1 e3⟩,
        fun c => ⟨⟨⟨c.steps, c.nodes⟩, c.publics⟩, c.checks⟩⟩
    · rename_i e
      exact (spec_ok _).2 ⟨nofun, fun c => absurd (hb.2 c.earlier) e⟩
  · rename_i c
    refine (spec_ok _).2 ⟨nofun, fun E => absurd ?_ c⟩
    obtain ⟨e1, e2, e3, e4, e5, e6⟩ := E.earlier
    have e5 := e5.length_le
    have e6 := e6.length_le
    simp only [bareLines, bareChecks, List.length_map] at e5 e6
    simp only [Bool.and_eq_true, is_true, decide_eq_true_eq, ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]
    exact ⟨⟨⟨⟨⟨⟨⟨E.runs.1, E.runs.2.1⟩, E.runs.2.2.1⟩, E.runs.2.2.2.1⟩, e1.length_le, e3.length_le⟩, e2.length_le, e6⟩, e4.length_le,
      E.runs.2.2.2.2⟩, e5⟩

theorem verdicts_holds : Verdicts := fun W P r => ⟨verdict_in_spec P r, rings_in_spec P r, tail_of P W r⟩

/-- A loop that appends nothing for each number from the length of a list up to n. -/
theorem fill_none (body : Span × alloc.vec.Vec store.Data → Result (ControlFlow (Span × alloc.vec.Vec store.Data) (alloc.vec.Vec store.Data)))
    (hb : ∀ it v, body (it, v) = do
      let (o, it') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize it
      match o with
      | none => ok (.done v)
      | some _ => do
        let u ← alloc.vec.Vec.push v store.Data.None
        ok (.cont (it', u))) (v : alloc.vec.Vec store.Data) (a n : Usize) (ha : a.val = v.val.length) :
    loop body (⟨a, n⟩, v) ⦃ u => u.val = v.val ++ List.replicate (n.val - v.val.length) .None ⦄ := by
  refine span_loop stepsSize _ (fun k (u : alloc.vec.Vec store.Data) => u.val = v.val ++ List.replicate (k - a.val) .None) _ _ _ _ (by simp) ?_ ?_
  · intro i it it' u h1 h2 e I
    have : n.val ≤ Usize.max := by scalar_tac
    simp only [hb, e, bind_tc_ok]
    exact spec_bind (alloc.vec.Vec.push_spec u _ (by rw [I]; simp; omega)) fun z hz => (spec_ok _).2 (.inl ⟨_, rfl, by
      rw [hz, I, List.append_assoc, ← List.replicate_succ', Nat.succ_sub h1]⟩)
  · intro it it' u e I
    simp only [hb, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [I]; congr 2; omega⟩

theorem cell_prefix {α : Type} [Inhabited α] {a b : List α} (h : a <+: b) {i : ℕ} (hi : i < a.length) : b[i]! = a[i]! := by
  obtain ⟨c, rfl⟩ := h
  simp [List.getElem?_append_left hi]

/-- A list of vectors, filled with nothing, under longer lists of shapes. -/
theorem shows_grow {P P' : Plan} {d : ℕ} (E : Extends P' P d) {l : List store.Data} {x : ℕ → Vec} (h : Shows P l x) :
    Shows P' (l ++ List.replicate (P'.publics.val.length - l.length) .None) fun p => if p < P.publics.val.length then x p else .none := by
  have le := E.earlier.2.2.1.length_le
  refine ⟨by simp [h.1]; omega, fun p hp => ?_⟩
  beta_reduce
  by_cases c : p < l.length
  · rw [List.getElem_append_left c, if_pos (h.1 ▸ c), shown, cell_prefix E.earlier.2.2.1 (h.1 ▸ c), deg, E.runs.2.2.1]
    exact h.2 p c
  · rw [List.getElem_append_right (by omega), List.getElem_replicate, if_neg (h.1 ▸ c)]; simp

theorem relayGrows_holds : RelayGrows := by
  intro W P
  have M := umax W
  refine ⟨fun id => ?_, fun c x P' hr C => ?_⟩
  · unfold relay.Relay.open relay.Relay.new relay.Relay.new_loop
    simp only [bind_assoc_eq]
    refine spec_bind (fill_none _ (fun _ _ => rfl) _ _ _ rfl) fun v hv => ?_
    step as ⟨t, ht⟩
    simp only [relay.firm.Desk.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default,
      core.option.Option.Insts.CoreDefaultDefault.default, bind_tc_ok, spec_ok]
    have hv : v.val = List.replicate P.publics.val.length .None := by simpa [alloc.vec.Vec.with_capacity] using hv
    exact ⟨rfl, ht, rfl, ⟨rfl, by simp⟩, ⟨by simp [hv], fun p hp => by simp [hv]⟩, rfl⟩
  · rw [cap_eq] at hr
    have n := C.next.1
    have no (h : ∀ r ∈ x.next, ¬ (1 ≤ r ∧ r ≤ rounds P + 1 ∧ Extends P' P (r - 1))) :
        (ok (.Err .Order, c) : Result (core.result.Result Unit Abort × relay.Relay)) ⦃ e c' =>
          if ∃ r ∈ x.next, 1 ≤ r ∧ r ≤ rounds P + 1 ∧ Extends P' P (r - 1) then
            e = .Ok () ∧ Coordinates P' c' { x with publics := fun p => if p < P.publics.val.length then x.publics p else .none }
          else e = .Err .Order ∧ c' = c ⦄ := (spec_ok _).2 ((if_neg fun ⟨r, a, b⟩ => h r a b).mpr ⟨rfl, rfl⟩)
    unfold relay.Relay.grow
    split
    · rename_i z
      refine no fun r hr c => ?_
      rw [z, Option.mem_def.1 hr] at n; simp at n; omega
    rename_i z
    have z : c.next.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
    rw [C.plan]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    split
    · rename_i g
      refine no fun r hr c => ?_
      rw [Option.mem_def.1 hr] at n; simp at n g; omega
    rename_i g
    have g : c.next.val ≤ rounds P + 1 := by simp at g; omega
    obtain ⟨r, er⟩ : ∃ r, x.next = some r := by
      cases e : x.next with
      | none => rw [e] at n; simp at n; omega
      | some r => exact ⟨r, rfl⟩
    rw [er] at n; simp only [Option.getD_some] at n
    step as ⟨i2, hi2⟩
    refine spec_bind (extending_holds _ _ _) fun b hb => ?_
    rw [hi2, n] at hb
    split
    · rename_i y
      have E := hb.1 y
      unfold relay.Relay.grow_loop
      refine spec_bind (fill_none _ (fun _ _ => rfl) _ _ _ (by simp)) fun v hv => (spec_ok _).2 ((if_pos ⟨r, er, by omega, by omega, E⟩).mpr ?_)
      have := E.runs.2.2.2.2
      refine ⟨rfl, rfl, ?_, C.g, ⟨C.next.1, fun a ha => (C.next.2 a ha).trans (by omega)⟩, ?_, C.tags⟩
      · rw [C.targets, allTargets, allTargets, preparers, preparers, E.runs.2.2.2.1]
      · simpa [hv] using shows_grow E C.publics
    · rename_i y
      refine no fun a ha c => y (hb.2 ?_)
      rw [er] at ha; cases ha; exact c.2.2

end Refine.SeedEngine.Batch.Proof.After
