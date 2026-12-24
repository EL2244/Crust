import Refine.LargeEngine.Proof.Program.Mass
/-! # The small calls of the builder -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program
variable {c : Program}

theorem count_eq (c : Program) (w : Wire) : Program.count c w = ok (nodeAt c.plan w.val).count := by
  unfold Program.count
  by_cases h : w.val < c.plan.nodes.val.length
  · simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, h, if_true, idx _ _ h, bind_tc_ok, nodeAt_lt h]
  · simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, h, if_false, nodeAt_ge (not_lt.1 h)]
theorem root_eq (P : Plan) (i : Usize) : Plan.root P i = ok (decide (IsRoot P i.val)) := by
  unfold Plan.root IsRoot
  by_cases h : i.val < P.nodes.val.length
  · simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, h, if_true, idx _ _ h, bind_tc_ok, nodeAt_lt h]
    cases P.nodes.val[i.val].op <;> simp
  · simp [h, nodeAt_ge (not_lt.1 h)]
theorem supply_spec (P : Plan) : Plan.supply P ⦃ r => r.val = supplyOf P ⦄ := by
  unfold Plan.supply supplyOf
  rcases e : P.tests.val with _ | ⟨T, l⟩
  · simp [empty_eq, e]
  · have i : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Test) P.tests 0#usize = ok T := idx' (by simp [e])
    simp only [empty_eq, e, i, bind_tc_ok, reduceCtorEq, decide_false, Bool.false_eq_true, if_false]
    cases r : T.rows <;> simp [r]
theorem open_eq (P : Plan) (w : Wire) : Plan.open P w = ok (decide (Open P w)) := by
  obtain ⟨s, e, hs⟩ := spec_imp_exists (supply_spec P)
  unfold Plan.open Open
  simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, e, hs, root_eq, bind_tc_ok]
  by_cases h : w.val < P.nodes.val.length
  · obtain ⟨y, ey, hy⟩ := spec_imp_exists (Usize.add_spec (x := w) (y := 1#usize) (by have := P.nodes.property; scalar_tac))
    have hy : y.val = w.val + 1 := by simpa using hy
    simp only [h, if_true, ey, bind_tc_ok, hy]
    split_ifs <;> simp_all
  · simp [h]
theorem at_some (c : Program) (w : Wire) : Program.at c (some w) = ok (nodeAt c.plan w.val, ruled c (Open c.plan w)) := by
  unfold Program.at
  by_cases h : w.val < c.plan.nodes.val.length
  · simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, h, if_true, idx _ _ h, bind_tc_ok, nodeAt_lt h, nodeClone, open_eq]
    simp [ruled, rule]
  · simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, h, if_false, nodeAt_ge (not_lt.1 h)]
    simp [ruled, rule, Open, h]
theorem at_head (c : Program) (l : List Wire) : Program.at c l.head? = ok (firstOf c.plan l, ruled c (∃ w ∈ l.head?, Open c.plan w)) := by
  cases l with
  | nil => simp [Program.at, firstOf, nodeAt, ruled, rule]
  | cons w l => simp [at_some, firstOf]
theorem laned_eq (s : Shape) : Shape.laned s = ok (decide (Laned' s)) := by cases s <;> simp [Shape.laned, Laned']
theorem single_eq (s : Shape) : Shape.single s = ok (decide (Single s)) := by cases s <;> simp [Shape.single, Single]
theorem wide_eq (t : To) : To.wide t = ok (decide (Widens t)) := by cases t <;> simp [To.wide, Widens]
theorem same_eq (t : To) : To.same t = ok (decide (∃ s, t = .Same s)) := by cases t <;> simp [To.same]
theorem admits_eq (c : Program) (ρ : Ring) (s : Shape) : Program.admits c ρ s = ok (decide (Admits c.plan.terms.slots.val ρ s)) := by
  unfold Program.admits Admits
  simp only [ringEq, ringNe, shapeEq, bind_tc_ok]
  by_cases h : ρ = .Huge
  · simp [h]
  · cases s <;> simp [h]
    split_ifs <;> simp_all
theorem step_next {it it' : Span} {o} (e : nextOf it = ok (o, it')) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (o, it') := e

variable [W : Fact Words64]
theorem wider_eq (ρ : Ring) : base.Ring.wider ρ = ok (wider ρ) := by
  refine eq_ok (spec_mono (Calls.Ring.wider_spec ρ) fun _ h => ?_)
  rw [h]; cases ρ <;> rfl
theorem bits_eq (ρ : Ring) : base.Ring.bits ρ = ok (word (bitsOf ρ)) := eq_ok (spec_mono (Calls.Ring.bits_spec ρ) fun _ h => word_eq h)
theorem takes_eq (t : To) (ρ : Ring) (k : Usize) : To.takes t ρ k = ok (decide (Takes t ρ k.val)) := by
  unfold To.takes Takes
  cases t <;> simp only [ringNe, shapeEq, wider_eq, bind_tc_ok]
  case Coordinates p =>
    by_cases h1 : p = 1#usize
    · subst h1; cases wider ρ <;> simp [multiple_eq]
    · by_cases h8 : p = 8#usize
      · subst h8; cases wider ρ <;> simp [multiple_eq]
      · have a : p.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by simpa using e))
        have b : p.val ≠ 8 := fun e => h8 (UScalar.eq_of_val_eq (by simpa using e))
        cases wider ρ <;> simp [h1, h8, a, b]
  case Level => cases wider ρ <;> simp [multiple_eq]
  case Rows => by_cases h : ρ = .Q <;> simp [h, multiple_eq]
  case Same s => by_cases h : s = .OnePlain <;> simp [h]
  all_goals simp
omit W in
theorem slots_le {t : points.Terms} (h : Valid t) : t.slots.val ≤ 256 := by have := h.slots; have := h.apart; omega
omit W in
theorem lanes_le (ρ : Ring) : lanes ρ ≤ 4 := by cases ρ <;> simp [lanes]
theorem gives_eq (t : To) {T : points.Terms} (h1 : T.slots.val ≤ 256) (ρ : Ring) (k : Usize) (hk : k.val < 2 ^ 40) :
    To.gives t T ρ k = ok ((gives t T.slots.val ρ k.val).1, word (gives t T.slots.val ρ k.val).2) := by
  have h2 := lanes_le ρ
  have hv : T.slots.val * lanes ρ ≤ 1024 := Nat.mul_le_mul h1 h2
  have a : T.slots.val * lanes ρ * k.val < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_right _ hv) (by omega)
  have b : T.slots.val * k.val < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) (by omega)
  have d : lanes ρ * k.val < 2 ^ 64 := lt_of_le_of_lt (Nat.mul_le_mul_right _ h2) (by omega)
  have e2 : base.Ring.lanes ρ = ok (word (lanes ρ)) := eq_ok (spec_mono (Calls.Ring.lanes_spec ρ) fun _ h => word_eq h)
  have v1 : (word (T.slots.val * lanes ρ)).val = _ := word_val (by omega)
  have v2 : (word (lanes ρ)).val = _ := word_val (by omega)
  have e1 : points.Terms.values T ρ = ok (word (T.slots.val * lanes ρ)) := by
    unfold points.Terms.values; rw [e2, bind_tc_ok, mul_eq _ _ (by rw [v2]; omega), v2]
  unfold To.gives gives
  rw [e1, bind_tc_ok]
  cases t <;> dsimp only
  case Rows => rw [mul_eq _ _ (by rwa [v1]), bind_tc_ok, div_eq _ _ (by simp), bind_tc_ok, v1, word_val a]; rfl
  case Plain => rw [mul_eq _ _ (by rwa [v1]), bind_tc_ok, v1]
  case Slots => rw [mul_eq _ _ b, bind_tc_ok]
  case Equal => rw [mul_eq _ _ (by rwa [v1]), bind_tc_ok, v1]
  case Same => rw [word_of_val]
  case Load => rw [e2, bind_tc_ok, mul_eq _ _ (by rwa [v2]), bind_tc_ok, v2]
  case Packed => rw [mul_eq _ _ (by simp; omega), bind_tc_ok]; rfl
  case Coordinates p =>
    have hp : (word (max p.val (1#usize).val)).val = max p.val 1 := word_val (by have := p.hBounds; have := umax; simp; scalar_tac)
    rw [mul_eq _ _ (by simp; omega), bind_tc_ok, max_eq, bind_tc_ok, div_eq _ _ (by rw [hp]; omega), bind_tc_ok, hp, word_val (by simp; omega)]; rfl
  case Level => rw [div_eq _ _ (by simp), bind_tc_ok]; rfl

theorem node_eq (h : mass c.plan < 2 ^ 60) (ρ : Ring) (k : Usize) (s : Shape) (op : Op) (r : Usize) :
    Program.node c ρ k s op r = ok (addNode ρ k.val s op r.val c) := by
  have := nodes_le c.plan
  unfold Program.node
  simp only [need_eq, bind_tc_ok, ruled_plan, push_eq _ _ (show c.plan.nodes.val.length < 2 ^ 63 by omega),
    last_eq _ _ (show c.plan.nodes.val.length < 2 ^ 63 by omega), addNode_run, word_of_val]
  simp [ruled, rule, withNode]; congr
theorem step_eq (h : mass c.plan < 2 ^ 60) (r : Usize) (kind : Kind) (ρ : Ring) (k : Usize) (f : Form) (out : Wire) :
    Program.step c r kind ρ k f out = ok (addStep r.val kind ρ k.val f out c).2 := by
  have := steps_le c.plan
  unfold Program.step
  simp only [max_eq, bind_tc_ok, push_eq _ _ (show c.plan.steps.val.length < 2 ^ 63 by omega), addStep_run, word_of_val, withStep]
theorem words_loop_eq (h : mass c.plan < 2 ^ 60) (code : Code) : Program.words_loop c code 0#usize = ok (c.plan.terms, c.plan.nodes,
    c.plan.steps, c.plan.pools, c.plan.last, c.plan.tests, c.plan.groups, c.plan.values, c.refused, word (poolOf c.plan code)) := by
  have hl := pools_le c.plan
  refine eq_ok (loop.spec_decr_nat (fun x : Usize => c.plan.pools.val.length - x.val) (fun x => x.val ≤ poolOf c.plan code) _ _ _ ?_ (by simp))
  intro x hx
  have h0 := poolOf_le (P := c.plan) code
  unfold Program.words_loop.body
  by_cases hi : x.val < c.plan.pools.val.length
  · simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, hi, if_true, idx _ _ hi, bind_tc_ok, codeNe, unc]
    by_cases e : c.plan.pools.val[x.val].1 = code
    · have : x.val = poolOf c.plan code := le_antisymm hx (by
        by_contra hh
        have := List.not_of_lt_findIdx (not_le.1 hh)
        simp [e] at this)
      simp only [ne_eq, e, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, spec_ok]
      rw [← this, word_of_val]
    · have : x.val ≠ poolOf c.plan code := fun hh => e (by
        have := poolOf_code (P := c.plan) code (hh ▸ hi); rwa [← hh, poolAt_lt hi] at this)
      simp only [ne_eq, e, not_false_eq_true, decide_true, if_true, add_eq x 1#usize (by simp; omega), bind_tc_ok, spec_ok]
      rw [word_val (by simp; omega)]; simp; omega
  · simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length, hi, if_false, spec_ok]
    rw [word_eq (show x.val = poolOf c.plan code by omega)]
theorem words_eq (h : mass c.plan < 2 ^ 60) (code : Code) (k : Usize) (hk : k.val < 2 ^ 60) :
    Program.words c code k = ok (takeWords code k.val c) := by
  have hl := pools_le c.plan
  have h0 := poolOf_le (P := c.plan) code
  have hp := pool_le c.plan (poolOf c.plan code)
  have hw : (word (poolOf c.plan code)).val = _ := word_val (by omega)
  unfold Program.words
  rw [words_loop_eq h, bind_tc_ok]
  simp only [unc]
  have tail (v : alloc.vec.Vec (Code × Usize)) (x : Usize) (hv : v.val[poolOf c.plan code]? = some (code, x)) (hx : x.val ≤ mass c.plan)
      (hn : v.val.length < 2 ^ 62) {β : Type} (F : alloc.vec.Vec (Code × Usize) → Usize → Result β) :
      (do let p ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Code × Usize)) v (word (poolOf c.plan code))
          let i3 ← p.1.2 + k
          let q ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Code × Usize)) (p.2 (p.1.1, i3)) (word (poolOf c.plan code))
          let i5 ← q.2 - k
          F (p.2 (p.1.1, i3)) i5) = F (vec (v.val.set (poolOf c.plan code) (code, word (x.val + k.val)))) x := by
    have hi := (List.getElem?_eq_some_iff.1 hv).1
    rw [idxMut' (by rwa [hw]), bind_tc_ok]
    dsimp only
    rw [add_eq _ _ (by omega), bind_tc_ok, hw,
      idx' (x := (code, word (x.val + k.val))) (by rw [hw, vec_val (by simp; omega)]; simp [hi]), bind_tc_ok]
    dsimp only
    rw [sub_eq _ _ (by rw [word_val (by omega)]; omega), bind_tc_ok, word_val (by omega), Nat.add_sub_cancel, word_of_val]
  by_cases e : poolOf c.plan code < c.plan.pools.val.length
  · have hc := poolOf_code (P := c.plan) code e
    rw [if_neg (by rw [UScalar.eq_equiv, hw]; simp; omega), bind_tc_ok]
    refine Eq.trans ?_ ((tail c.plan.pools (poolAt c.plan (poolOf c.plan code)).2 (by rw [poolAt_lt e] at hc ⊢; rw [List.getElem?_eq_getElem e]; exact congrArg some (Prod.ext hc rfl)) hp (by omega) fun v i => ok ((⟨word (poolOf c.plan code), i⟩ : Words), ({ c with plan.pools := v } : Program))).trans ?_)
    · rfl
    simp [takeWords_run, wordsOf, withWords, morePools, e]
  · have e0 : poolOf c.plan code = c.plan.pools.val.length := by omega
    have hs := snoc_val (v := c.plan.pools) (code, 0#usize) (by omega)
    rw [if_pos (by rw [UScalar.eq_equiv, hw]; simpa), push_eq _ _ (by omega), bind_tc_ok]
    refine Eq.trans ?_ ((tail (snoc c.plan.pools (code, 0#usize)) 0#usize (by rw [hs, e0]; simp) (by simp) (by rw [hs]; simp; omega) fun v i => ok ((⟨word (poolOf c.plan code), i⟩ : Words), ({ c with plan.pools := v } : Program))).trans ?_)
    · rfl
    simp [takeWords_run, wordsOf, withWords, morePools, e0, poolAt_ge, hs]

theorem source_eq (h : mass c.plan < 2 ^ 50) (ρ s) (k : Usize) (hk : k.val < 2 ^ 50) : Program.source c ρ s k = ok (source ρ s k.val c) := by
  unfold Program.source
  have := mass_withWords (P := c.plan) (.Source ρ s) k.val (by omega) (by omega)
  simp only [admits_eq, need_eq, bind_tc_ok, words_eq (c := ruled c _) (show mass c.plan < _ by omega) _ k (by omega), takeWords_run, ruled_plan, unc]
  rw [node_eq (by simp; omega)]
  simp only [source, bind_run, plan_run, rule_run, takeWords_run, ruled_plan, decide_eq_true_eq]; rfl
theorem given_eq (h : mass c.plan < 2 ^ 50) (ρ s) (k : Usize) : Program.given c ρ s k = ok (given ρ s k.val c) := by
  unfold Program.given
  have e : (if decide (Admits c.plan.terms.slots.val ρ s) = true then ok (decide (ρ ≠ .Huge)) else ok false : Result Bool) =
    ok (decide (Admits c.plan.terms.slots.val ρ s ∧ ρ ≠ .Huge)) := by split <;> simp_all
  simp only [admits_eq, ringNe, need_eq, bind_tc_ok, e]
  rw [node_eq (by simp; omega)]
  simp only [given, bind_run, plan_run, rule_run, decide_eq_true_eq]; rfl
theorem chosen_eq (h : mass c.plan < 2 ^ 50) (ρ s) (k r : Usize) : Program.chosen c ρ s k r = ok (chosen ρ s k.val r c) := by
  unfold Program.chosen
  have e : (if decide (Laned' s) = true then if r > 0#usize then ok (c, decide (c.plan.terms.slots > 1#usize)) else ok (c, false)
      else ok (c, false) : Result (Program × Bool)) = ok (c, decide (Laned' s ∧ 0 < r.val ∧ 1 < c.plan.terms.slots.val)) := by
    split_ifs <;> simp_all
  simp only [laned_eq, ringNe, need_eq, bind_tc_ok, e, ruled_ruled, unc]
  rw [node_eq (by simp; omega)]
  simp only [chosen, bind_run, plan_run, rule_run, decide_eq_true_eq, and_assoc]; rfl
theorem part_eq (h : mass c.plan < 2 ^ 50) (w a k : Usize) : Program.part c w a k = ok (part w a k.val c) := by
  unfold Program.part
  have e : (if a ≤ (nodeAt c.plan w.val).count then (do let i ← (nodeAt c.plan w.val).count - a; ok (decide (k ≤ i))) else ok false :
      Result Bool) = ok (decide (a.val + k.val ≤ (nodeAt c.plan w.val).count.val)) := by
    have := count_le c.plan w.val
    split
    · rename_i hh
      rw [UScalar.le_equiv] at hh
      rw [sub_eq _ _ hh, bind_tc_ok]; simp only [UScalar.le_equiv, word_val (show (nodeAt c.plan w.val).count.val - a.val < 2 ^ 64 by omega)]
      congr 2; simp only [eq_iff_iff]; omega
    · rename_i hh
      rw [UScalar.le_equiv] at hh
      simp; omega
  simp only [at_some, need_eq, bind_tc_ok, unc, e, ruled_ruled]
  rw [node_eq (by simp; omega)]
  simp only [part, bind_run, plan_run, rule_run, decide_eq_true_eq]
theorem cast_eq (h : mass c.plan < 2 ^ 50) (w : Wire) : Program.cast c w = ok (cast w c) := by
  unfold Program.cast
  have e (p q : Prop) [Decidable p] [Decidable q] : (if decide p = true then ok true else ok (decide q) : Result Bool) = ok (decide (p ∨ q)) := by
    split <;> simp_all
  have e' (p : Prop) [Decidable p] : (if decide p = true then ok .Wide else ok .Small : Result Ring) = ok (if p then .Wide else .Small) := by
    split <;> simp_all
  simp only [at_some, need_eq, bind_tc_ok, unc, ringEq, shapeEq, e, e', ruled_ruled]
  rw [node_eq (by simp; omega)]
  simp only [cast, bind_run, plan_run, rule_run, Bool.and_eq_true, decide_eq_true_eq]; congr

end Refine.LargeEngine.Build
