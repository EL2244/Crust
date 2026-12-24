import Refine.SeedEngine.Proof.Program.Basic
/-! # Drawn wires, masks and inputs -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem loop_done {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : body x = ok (.done y)) : loop body x = ok y := by
  rw [loop, h]; simp
theorem loop_cont {α β : Type} {body : α → Result (ControlFlow α β)} {x x' : α} (h : body x = ok (.cont x')) :
    loop body x = loop body x' := by
  conv_lhs => rw [loop, h]
  simp
theorem useEq_eq (a b : Use) : program.Use.Insts.CoreCmpPartialEqUse.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [program.Use.Insts.CoreCmpPartialEqUse.eq, read_discriminant, program.Use.read_discriminant]
theorem unitEq_eq (a b : program.Unit) : program.Unit.Insts.CoreCmpPartialEqUnit.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [program.Unit.Insts.CoreCmpPartialEqUnit.eq, read_discriminant, program.Unit.read_discriminant, lift]
theorem familyEq_eq (a b : Family) : program.Family.Insts.CoreCmpPartialEqFamily.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;>
    simp [program.Family.Insts.CoreCmpPartialEqFamily.eq, read_discriminant, program.Family.read_discriminant, lift]
  split <;> simp_all
theorem pairEq_eq (a b : Usize × Usize) :
    Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqUsize core.cmp.PartialEqUsize a b = ok (decide (a = b)) := by
  obtain ⟨a, a'⟩ := a
  obtain ⟨b, b'⟩ := b
  by_cases h : a = b <;> simp [Pair.Insts.CoreCmpPartialEqPair.eq, h]
theorem members_zero : program.members 0#u32 = ok (vec []) := by
  refine eq_ok (spec_mono (members_spec _) fun r h => vec_eq ?_)
  have : listed (0#u32 : U32).val = [] := by simp [listed]
  rw [this] at h
  simpa [nats] using h
theorem zero_word : word 0 = 0#usize := (word_eq (x := 0#usize) rfl).symm
theorem one_word : word 1 = 1#usize := (word_eq (x := 1#usize) rfl).symm

/-- The search for the last region with these fields. -/
theorem search_eq (v : alloc.vec.Vec Region) (G : Region) (h1 : G.copy = none) (h2 : G.apart = false)
    (h3 : G.len = 0#usize) (h4 : G.start = 0#usize) :
    Program.drawn_as_loop0 ⟨0#usize, v.len⟩ v G.«name» G.stream G.family G.unit G.slot G.also v.len =
      ok (word ((((List.range v.val.length).filter fun i => { v.val[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD
        v.val.length)) := by
  unfold Program.drawn_as_loop0
  refine eq_ok (index_loop _ (fun k (a : Usize) => a = word ((((List.range k).filter fun i =>
    { v.val[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD v.val.length)) _ _ _ _ (by simp) (by simp [len_eq]) ?_ ?_)
  · intro i it it' a hi e ha
    have hi : i.val < v.val.length := by simpa using hi
    have key : ({ v.val[i.val]! with len := 0#usize, start := 0#usize } = G) ↔ (v.val[i.val]!).stream = G.stream ∧
        (v.val[i.val]!).family = G.family ∧ (v.val[i.val]!).unit = G.unit ∧ (v.val[i.val]!).also = G.also ∧ (v.val[i.val]!).copy = none ∧
        (v.val[i.val]!).«name» = G.«name» ∧ (v.val[i.val]!).slot = G.slot ∧ (v.val[i.val]!).apart = false := by
      cases G; simp only at h1 h2 h3 h4; subst h1 h2 h3 h4; simp only [Region.mk.injEq]; tauto
    have same : ¬ ({ v.val[i.val]! with len := 0#usize, start := 0#usize } = G) → a = word ((((List.range (i.val + 1)).filter fun i =>
        { v.val[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD v.val.length) := fun hn => by
      rw [List.range_succ, List.filter_append, List.filter_cons_of_neg (by simpa using hn), List.filter_nil, List.append_nil]; exact ha
    have next : ({ v.val[i.val]! with len := 0#usize, start := 0#usize } = G) → i = word ((((List.range (i.val + 1)).filter fun i =>
        { v.val[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD v.val.length) := fun hn => by
      rw [List.range_succ, List.filter_append, List.filter_cons_of_pos (by simpa using hn), List.filter_nil, List.getLast?_concat]; simp
    simp only [Program.drawn_as_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx v i hi, useEq_eq, familyEq_eq, unitEq_eq, pairEq_eq,
      core.option.Option.is_none, decide_eq_true_eq, Option.isNone_iff_eq_none]
    rw [key] at same next
    split_ifs <;> rw [spec_ok] <;> refine ⟨_, rfl, ?_⟩ <;>
      first | exact next ⟨‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, Bool.eq_false_iff.2 ‹_›⟩ | exact same (by rw [Bool.eq_false_iff]; tauto)
  · intro it it' a e ha
    simp only [Program.drawn_as_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using ha⟩

theorem snoc_set {T : Type} (v : alloc.vec.Vec T) (x y : T) (h : v.val.length + 1 < 2 ^ 32) :
    vec ((snoc v x).val.set v.val.length y) = snoc v y := by rw [snoc_val x h, snoc]; simp
theorem snoc_last {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (x : T) (h : v.val.length + 1 < 2 ^ 32) :
    (snoc v x).val[v.val.length]! = x := by rw [snoc_val x h]; simp
theorem snoc_length {T : Type} (v : alloc.vec.Vec T) (x : T) (h : v.val.length + 1 < 2 ^ 32) :
    (snoc v x).val.length = v.val.length + 1 := by rw [snoc_val x h]; simp
theorem one_vec {T : Type} (x : T) : (vec [x]).val = [x] := vec_val (by simp)
theorem one_len {T : Type} (x : T) : (vec [x]).len = 1#usize := by rw [len_eq, one_vec]; exact one_word
theorem nil_len {T : Type} : (vec ([] : List T)).len = 0#usize := by rw [len_eq, vec_nil]; exact zero_word
theorem one_idx {T : Type} (x : T) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) (vec [x]) 0#usize = ok x := by
  have : Inhabited T := ⟨x⟩
  rw [idx _ _ (by simp [one_vec]), one_vec]; rfl
theorem next01 : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨0#usize, 1#usize⟩ = ok (some 0#usize, ⟨1#usize, 1#usize⟩) := by
  rw [next_some _ _ (by simp)]; exact congrArg (fun a => ok (some 0#usize, (⟨a, 1#usize⟩ : core.ops.range.Range Usize))) one_word
theorem next11 : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨1#usize, 1#usize⟩ = ok (none, ⟨1#usize, 1#usize⟩) :=
  next_none _ _ le_rfl
theorem next00 : core.iter.range.IteratorRange.next core.iter.range.StepUsize ⟨0#usize, 0#usize⟩ = ok (none, ⟨0#usize, 0#usize⟩) :=
  next_none _ _ le_rfl
theorem add_zero' (a : Usize) (h : a.val < 2 ^ 32) : a + 0#usize = ok a := by rw [add_eq _ _ (by simpa using h)]; simp
theorem one_add_zero : 1#usize + 0#usize = ok 1#usize := add_zero' _ (by simp)
theorem push_nil {T : Type} (x : T) : (vec []).push x = ok (vec [x]) := by rw [push_eq _ _ (by simp), snoc_nil]

theorem copies_eq (v : alloc.vec.Vec Region) (p u f y U a l) : Program.drawn_as_loop1 ⟨0#usize, 0#usize⟩ v p u f y U a l = ok v := by
  unfold Program.drawn_as_loop1
  refine loop_done ?_
  simp only [Program.drawn_as_loop1.body, next00, bind_tc_ok, uncurry_apply_pair]
/-- The one turn of the loop that lengthens the region and adds the wire. -/
theorem grow_eq (d : Program) (hf : d.follows = false) {ring : Ring} (hr : RingOk ring) (hl : d.plan.nodes.val.length + 1 < 2 ^ 32)
    (count len : Usize) (known : U32) (a b : Usize) (ha : a.val < d.plan.regions.val.length) (ha' : a.val < 2 ^ 32)
    (G : Region) (hG : d.plan.regions.val[a.val]! = G) (hb : G.len.val + len.val < 2 ^ 32) :
    Program.drawn_as_loop2 ⟨0#usize, 1#usize⟩ d ring count len known a b (vec []) =
      ok ((newNode ring count 0#usize known (.Drawn a b) { d with plan.regions := vec (d.plan.regions.val.set a.val
        { G with len := word (G.len.val + len.val) }) }).2,
        vec [word d.plan.nodes.val.length]) := by
  unfold Program.drawn_as_loop2
  rw [loop_cont (by
    simp only [Program.drawn_as_loop2.body, next01, bind_tc_ok, uncurry_apply_pair, add_zero' a ha', idxMut _ _ ha, hG, add_eq _ _ hb]
    rw [node_eq' (by exact hf) hr (by exact hl)]
    simp only [bind_tc_ok, push_nil]
    rfl)]
  refine loop_done ?_
  simp only [Program.drawn_as_loop2.body, next11, bind_tc_ok, uncurry_apply_pair]
  rfl
theorem loop3_eq : @Program.drawn_as_loop3 = @Program.drawn_as_loop2 := rfl

/-- What the calls that draw read of Sound. -/
structure Lite (c : Program) (n : ℕ) : Prop where
  small : n < 2 ^ 32 - 2 ^ 20
  terms : Valid c.plan.terms
  follows : c.follows = false
  named : c.«name» = (0#usize, 0#usize)
  nodes : c.plan.nodes.val.length ≤ n
  regions : c.plan.regions.val.length ≤ n
  lens : (c.plan.regions.val.map fun G => G.len.val + 1).sum ≤ n
theorem lite (h : Sound c n) : Lite c n := ⟨h.small, h.terms, h.modes.1, h.modes.2.1, h.lengths.1, h.regions_le, h.sums.2.1⟩
theorem Lite.step (h : Lite c n) (s : Step) : Lite (addStep s c).2 n := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
theorem Lite.need (h : Lite c n) (p : Prop) : Lite (need c p) n := ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩
theorem beforeAs_le (h : Lite c n) (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) : (beforeAs c u family unit slot).len.val ≤ n := by
  by_cases e : spotAs c u family unit slot < c.plan.regions.val.length
  · rw [beforeAs_old c _ _ _ _ e, ← region_eq e]
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun G : Region => G.len.val + 1) (List.getElem_mem e))
    have := h.lens
    omega
  · rw [beforeAs_new c _ _ _ _ e]; exact Nat.zero_le _

theorem unitNe_eq (a b : program.Unit) :
    core.cmp.PartialEq.ne.trait_default program.Unit.Insts.CoreCmpPartialEqUnit a b = ok (!decide (a = b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, unitEq_eq]
theorem drawnAs_eq (W : Words64) (h : Lite c n) (u : Use) (family : Family) {ring : Ring} (hr : RingOk ring) (count : Usize)
    (unit : program.Unit) (slot : Usize) (hc : n + room ring count.val < 2 ^ 32) :
    Program.drawn_as c u family (ring, count) (unit, word (room ring count.val)) (slot, 0#u32) =
      ok ((vec [word c.plan.nodes.val.length], word (spotAs c u family unit slot)), (drawnAs u family ring count unit slot false c).2) := by
  have hs := h.small
  have h1 := h.regions
  have h2 := h.nodes
  have h3 := spotAs_le c u family unit slot
  have h4 := beforeAs_le h u family unit slot
  have search := search_eq c.plan.regions (opensAs u family unit slot) rfl rfl rfl rfl
  have hw : (word (spotAs c u family unit slot)).val = spotAs c u family unit slot := word_val (by omega)
  have hroom : (word (room ring count.val)).val = room ring count.val := word_val (by omega)
  change Program.drawn_as_loop0 _ _ (0#usize, 0#usize) u family unit slot 0#u32 _ = ok (word (spotAs c u family unit slot)) at search
  unfold Program.drawn_as
  simp only [uncurry_apply_pair, familyEq_eq, binary_eq, unitNe_eq, need_eq, bind_tc_ok, need_need]
  rw [need_congr c (q := family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large) (by simp; tauto), knows_eq W (by exact h.terms), knows_need, admits_need, need_need,
    need_congr c (q := Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large)) and_comm]
  simp only [bind_tc_ok, uncurry_apply_pair, need_plan, need_name, h.named, search, members_zero, nil_len, one_add_zero, cap_eq']
  have plan : (drawnAs u family ring count unit slot false c).2.plan = { c.plan with
      regions := vec (grownAs c u family unit slot (room ring count.val)), nodes := snoc c.plan.nodes (drawnNodeAs c u family ring count unit slot false) } := rfl
  by_cases e : spotAs c u family unit slot < c.plan.regions.val.length
  · have eb : c.plan.regions.val[(word (spotAs c u family unit slot)).val]! = beforeAs c u family unit slot := by
      rw [hw]; exact (beforeAs_old c u family unit slot e).symm
    rw [if_neg (fun q => by have := congrArg UScalar.val q; rw [hw] at this; simp at this; omega), idx _ _ (by omega), bind_tc_ok, loop3_eq, eb,
      grow_eq (need c _) h.follows hr (by simp; omega) _ _ _ _ _ (by simp; omega) (by omega) _ eb (by omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, need_plan, hw, hroom]
    refine congrArg ok (Prod.ext rfl (ext' ?_ rfl rfl rfl rfl rfl Iff.rfl))
    rw [plan, grownAs, if_pos e, List.append_nil]
    rfl
  · have e' : spotAs c u family unit slot = c.plan.regions.val.length := by omega
    have hl : c.plan.regions.val.length + 1 < 2 ^ 32 := by omega
    have eb : (snoc c.plan.regions (opensAs u family unit slot)).val[(word (spotAs c u family unit slot)).val]! = beforeAs c u family unit slot := by
      rw [hw, beforeAs_new c _ _ _ _ e, e', snoc_last _ _ hl]
    have eo : (⟨u, family, unit, slot, 0#u32, (0#usize, 0#usize), none, false, 0#usize, 0#usize⟩ : Region) =
      opensAs u family unit slot := rfl
    have hi : (word (spotAs c u family unit slot)).val < (snoc c.plan.regions (opensAs u family unit slot)).val.length := by
      rw [hw, snoc_length _ _ hl]; omega
    rw [if_pos (by rw [e', len_eq]), eo, push_eq _ _ hl, bind_tc_ok, copies_eq, bind_tc_ok, idx _ _ hi, bind_tc_ok, eb,
      grow_eq _ (by exact h.follows) hr (by simp; omega) _ _ _ _ _ (by exact hi) (by omega) _ (by exact eb) (by omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, hw, hroom]
    refine congrArg ok (Prod.ext rfl (ext' ?_ rfl rfl rfl h.named.symm rfl Iff.rfl))
    rw [plan, grownAs, if_neg e, ← snoc_val _ hl]
    rfl

theorem Lite.drawnIn (W : Words64) (h : Lite c n) (u : Use) (family : Family) {ring : Ring} (hr : RingOk ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) : Program.drawn_in c u family ring count 0#u32 =
      ok (vec [word c.plan.nodes.val.length], (drawn u family ring count false c).2) := by
  have hs := h.small
  have h1 := h.regions
  have h2 := h.nodes
  have h3 := spot_le c u family ring
  have hl : c.plan.nodes.val.length + 1 < 2 ^ 32 := by omega
  have hw : (word (spot c u family ring)).val = spot c u family ring := word_val (by omega)
  have hn : (word c.plan.nodes.val.length).val = c.plan.nodes.val.length := word_val (by omega)
  have hg : (vec (grown c u family ring count)).val = grown c u family ring count := vec_val (by rw [grown_length]; omega)
  unfold Program.drawn_in Program.drawn_in_loop
  simp only [pieces_eq W hr count hc.2, slotOf_eq h.follows hr, bind_tc_ok, drawnAs_eq W h u family hr count _ _ hc.1, ← drawn_as, uncurry_apply_pair, one_len]
  rw [loop_cont (x' := (⟨1#usize, 1#usize⟩, (drawn u family ring count false c).2)), loop_done (y := (drawn u family ring count false c).2),
    bind_tc_ok]
  · simp only [Program.drawn_in_loop.body, next11, bind_tc_ok, uncurry_apply_pair]
  · simp only [Program.drawn_in_loop.body, next01, bind_tc_ok, uncurry_apply_pair, add_zero' (word (spot c u family ring)) (by omega), one_idx,
      drawn_regions, drawn_nodes]
    rw [idx _ _ (by rw [hg, hw, grown_length]; omega), bind_tc_ok, idxMut _ _ (by rw [hn, snoc_length _ _ hl]; omega)]
    simp only [bind_tc_ok, uncurry_apply_pair, hn, hw, hg, snoc_last _ _ hl, snoc_set _ _ _ hl, grown_spot,
      (before_fields c u family ring).2.2.2.1]
    rfl
theorem Lite.drawn (W : Words64) (h : Lite c n) (u : Use) (family : Family) {ring : Ring} (hr : RingOk ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) :
    Program.drawn c u family ring count = ok (drawn u family ring count false c) := by
  unfold Program.drawn
  simp only [h.drawnIn W u family hr count hc, bind_tc_ok, uncurry_apply_pair, one_idx]
  rfl
theorem drawnIn_eq (W : Words64) (h : Sound c n) (u : Use) (family : Family) {ring : Ring} (hr : RingOk ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) : Program.drawn_in c u family ring count 0#u32 =
      ok (vec [(drawn u family ring count false c).1], (drawn u family ring count false c).2) := (lite h).drawnIn W u family hr count hc
theorem drawn_eq (W : Words64) (h : Sound c n) (u : Use) (family : Family) {ring : Ring} (hr : RingOk ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) :
    Program.drawn c u family ring count = ok (drawn u family ring count false c) := (lite h).drawn W u family hr count hc
theorem source_eq (W : Words64) (h : Sound c n) (family : Family) {ring : Ring} (hr : RingOk ring) (count : Usize)
    (hc : n + room ring count.val < 2 ^ 32 ∧ count.val < 2 ^ 32) :
    Program.source c family ring count = ok (source family ring count c) := by
  unfold Program.source
  simp only [checks_eq hr, need_eq, bind_tc_ok]
  rw [need_congr c (q := ¬ Inner ring) (by simp)]
  exact drawn_eq W (h.need _) _ family hr count hc

/-- The one turn of the loop that adds the wire of a masked place. -/
theorem outs_eq {ring : Ring} (hr : RingOk ring) (V : alloc.vec.Vec Node) (x : Node) (hl : V.val.length + 2 < 2 ^ 32)
    (t p S U L R T M F i i1 o i2 D b C cv Q fm sl s k m g wd hd) (e : Bool) (a : Usize) (known : U32) (count round : Usize) :
    Program.masked_in_loop ⟨0#usize, 1#usize⟩ t p (snoc V x) S U L R T M F i i1 o i2 D b C cv Q fm sl s false k m g wd hd e a known ring count round
      (vec [word V.val.length]) (vec []) = ok (t, p, snoc (snoc V x) ⟨ring, count, round, known, false, x.slot, false, .Shown⟩, S, U, L, R, T, M,
        F, i, i1, o, i2, D, b, C, cv, Q, fm, sl, s, false, k, m, g, wd, hd, e || !decide (0 < count.val), vec [word (snoc V x).val.length]) := by
  have h1 : V.val.length + 1 < 2 ^ 32 := by omega
  have hl' : (snoc V x).val.length + 1 < 2 ^ 32 := by rw [snoc_length _ _ h1]; omega
  have hn : (word V.val.length).val = V.val.length := word_val (by omega)
  have ho : (word (snoc V x).val.length).val = (snoc V x).val.length := word_val (by omega)
  have first (y : Node) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node) (snoc (snoc V x) y) (word V.val.length) = ok x := by
    rw [idx _ _ (by rw [hn, snoc_length _ _ hl', snoc_length _ _ h1]; omega), hn, snoc_val y hl',
      getElem!_snoc_lt y (by rw [snoc_length _ _ h1]; omega), snoc_last _ _ h1]
  have second (y : Node) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Node) (snoc (snoc V x) y)
      (word (snoc V x).val.length) = ok (y, snoc (snoc V x)) := by
    rw [idxMut _ _ (by rw [ho, snoc_length _ _ hl']; omega), ho, snoc_last _ _ hl']
    congr 2; funext z; exact snoc_set _ _ _ hl'
  have turn : Program.masked_in_loop.body a known ring count round (vec [word V.val.length]) ⟨0#usize, 1#usize⟩ t p (snoc V x) S U L R T M F i
      i1 o i2 D b C cv Q fm sl s false k m g wd hd e (vec []) = ok (.cont (⟨1#usize, 1#usize⟩, t, p,
        snoc (snoc V x) ⟨ring, count, round, known, false, x.slot, false, .Shown⟩, S, U, L, R, T, M, F, i, i1, o, i2, D, b, C, cv, Q, fm, sl, s, false, k, m,
        g, wd, hd, e || !decide (0 < count.val), vec [word (snoc V x).val.length])) := by
    unfold Program.masked_in_loop.body
    rw [next01, bind_tc_ok, uncurry_apply_pair]
    dsimp only
    rw [node_eq' rfl hr hl', bind_tc_ok]
    simp only [newNode, addNode, need, uncurry_apply_pair, push_nil, bind_tc_ok, one_idx, first, second]
    rw [if_neg (by simp)]
    congr!
  have last (N e out) : Program.masked_in_loop.body a known ring count round (vec [word V.val.length]) ⟨1#usize, 1#usize⟩ t p N S U L R T M F i
      i1 o i2 D b C cv Q fm sl s false k m g wd hd e out = ok (.done (t, p, N, S, U, L, R, T, M, F, i, i1, o, i2, D, b, C, cv, Q, fm, sl, s, false, k, m, g, wd, hd, e, out)) := by
    unfold Program.masked_in_loop.body
    rw [next11, bind_tc_ok, uncurry_apply_pair]
  unfold Program.masked_in_loop
  refine Eq.trans (loop_cont (x' := (⟨1#usize, 1#usize⟩, t, p, snoc (snoc V x) ⟨ring, count, round, known, false, x.slot, false, .Shown⟩, S, U,
    L, R, T, M, F, i, i1, o, i2, D, b, C, cv, Q, fm, sl, s, false, k, m, g, wd, hd, e || !decide (0 < count.val), vec [word (snoc V x).val.length])) ?_)
    (loop_done ?_)
  · dsimp only; exact turn
  · dsimp only; exact last ..

/-- masked on the place that was added last. The round plays no part. -/
theorem maskedIn_any (W : Words64) (h : Sound c n) (round : Usize) (kind : Kind) {ring : Ring} (hr : RingOk ring) (count : Usize) (U : U32)
    (family : Family) (known : U32) (hc : n + count.val + room ring count.val < 2 ^ 32) :
    Program.masked_in (addStep (bare round kind ring count U) c).2 (word c.plan.steps.val.length) family known 0#u32 =
      ok (vec [outOf c (bare round kind ring count U) family], (masked (bare round kind ring count U) family known c).2) := by
  have hs := h.small
  have h1 := h.steps_le
  have h2 := h.lengths.1
  have h3 := h.lengths.2.1
  have hl : c.plan.nodes.val.length + 1 < 2 ^ 32 := by omega
  have ht : c.plan.steps.val.length + 1 < 2 ^ 32 := by omega
  have hp : c.plan.publics.val.length + 1 < 2 ^ 32 := by omega
  have hn : (word c.plan.nodes.val.length).val = c.plan.nodes.val.length := word_val (by omega)
  have ha : (word c.plan.steps.val.length).val = c.plan.steps.val.length := word_val (by omega)
  have hi (s : Step) : (word c.plan.steps.val.length).val < (snoc c.plan.steps s).val.length := by rw [ha, snoc_length _ _ ht]; omega
  have get (s : Step) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Step) (snoc c.plan.steps s) (word c.plan.steps.val.length) =
    ok s := by rw [idx _ _ (hi s), ha, snoc_last _ _ ht]
  have put (s : Step) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) (snoc c.plan.steps s)
      (word c.plan.steps.val.length) = ok (s, snoc c.plan.steps) := by
    rw [idxMut _ _ (hi s), ha, snoc_last _ _ ht]
    congr 2; funext x; exact snoc_set _ _ _ ht
  generalize hx : drawnNode c .Mask family ring count false = x
  have hxs : x.slot = slotOf c ring := by rw [← hx]; rfl
  have nodes : (drawn .Mask family ring count false (addStep (bare round kind ring count U) c).2).2.plan.nodes = snoc c.plan.nodes x := by
    rw [← hx]; rfl
  unfold Program.masked_in
  simp only [addStep_steps, get, bind_tc_ok]
  rw [show (bare round kind ring count U).ring = ring from rfl, show (bare round kind ring count U).count = count from rfl,
    show (bare round kind ring count U).round = round from rfl,
    ((lite h).step _).drawnIn W .Mask family hr count ⟨by omega, by omega⟩]
  simp only [bind_tc_ok, uncurry_apply_pair, one_idx, drawn_steps, addStep_steps, put]
  rw [shown_eq' (by exact hp)]
  simp only [bind_tc_ok, addShown, uncurry_apply_pair, put, one_len, new_eq, nodes]
  rw [show (drawn .Mask family ring count false (addStep (bare round kind ring count U) c).2).2.follows = false from h.modes.1,
    addStep_nodes, outs_eq hr _ x (by omega), bind_tc_ok]
  simp only [uncurry_apply_pair, one_idx, put, hxs, bind_tc_ok]
  subst hx
  refine congrArg ok (Prod.ext rfl (ext'' rfl rfl h.modes.1.symm rfl rfl rfl ?_))
  simp only [masked_refused, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq, drawn_refused, addStep_refused]
  have : Admits (addStep (bare round kind ring count U) c).2 family ↔ Admits c family := by cases family <;> rfl
  rw [this]
  simp only [bare]
  tauto
theorem masked_any (W : Words64) (h : Sound c n) (round : Usize) (kind : Kind) {ring : Ring} (hr : RingOk ring) (count : Usize) (U : U32)
    (family : Family) (known : U32) (hc : n + count.val + room ring count.val < 2 ^ 32) :
    Program.masked (addStep (bare round kind ring count U) c).2 (word c.plan.steps.val.length) family known =
      ok (masked (bare round kind ring count U) family known c) := by
  unfold Program.masked
  simp only [maskedIn_any W h round kind hr count U family known hc, bind_tc_ok, uncurry_apply_pair, one_idx]
  rfl
theorem listed_any (W : Words64) (h : Sound c n) (j : Usize) {ring : Ring} (hr : RingOk ring) (count round : Usize)
    (hc : n + count.val + room ring count.val < 2 ^ 32) : Program.listed c j ring count round = ok (listed' j ring count round c) := by
  have hs := h.small
  have h1 := h.steps_le
  unfold Program.listed
  simp only [mod32, shl_eq, bind_tc_ok]
  rw [step_eq' (by omega) h.kind.2, bind_tc_ok]
  exact masked_any W h round _ hr count _ _ _ hc
theorem input_any (W : Words64) (h : Sound c n) (j : Usize) {ring : Ring} (hr : RingOk ring) (count round : Usize)
    (hc : n + count.val + room ring count.val < 2 ^ 32) : Program.input c j ring count round = ok (input j ring count round c) := by
  unfold Program.input
  simp only [ringEq_eq, need_eq, bind_tc_ok]
  rw [need_congr c (q := ring = .Bit ∨ ring = .Residue) (by simp)]
  exact listed_any W (h.need _) j hr count round hc
theorem maskedIn_eq (W : Words64) (h : Sound c n) (round : Usize) (kind : Kind) {ring : Ring} (hr : RingOk ring) (count : Usize) (U : U32)
    (family : Family) (known : U32) (hc : n + count.val + room ring count.val + round.val + 4 < 2 ^ 32 - 2 ^ 20) :
    let s := bare round kind ring count U
    Program.masked_in (addStep s c).2 (addStep s c).1 family known 0#u32 =
      ok (vec [(masked s family known c).1], (masked s family known c).2) := maskedIn_any W h round kind hr count U family known (by omega)
theorem masked_eq (W : Words64) (h : Sound c n) (round : Usize) (kind : Kind) {ring : Ring} (hr : RingOk ring) (count : Usize) (U : U32)
    (family : Family) (known : U32) (hc : n + count.val + room ring count.val + round.val + 4 < 2 ^ 32 - 2 ^ 20) :
    let s := bare round kind ring count U
    Program.masked (addStep s c).2 (addStep s c).1 family known = ok (masked s family known c) :=
  masked_any W h round kind hr count U family known (by omega)
theorem listed_eq (W : Words64) (h : Sound c n) (j : Usize) {ring : Ring} (hr : RingOk ring) (count round : Usize)
    (hc : n + count.val + room ring count.val + round.val + 4 < 2 ^ 32 - 2 ^ 20) :
    Program.listed c j ring count round = ok (listed' j ring count round c) := listed_any W h j hr count round (by omega)
theorem input_eq (W : Words64) (h : Sound c n) (j : Usize) {ring : Ring} (hr : RingOk ring) (count round : Usize)
    (hc : n + count.val + room ring count.val + round.val + 4 < 2 ^ 32 - 2 ^ 20) :
    Program.input c j ring count round = ok (input j ring count round c) := input_any W h j hr count round (by omega)
theorem loose_eq (W : Words64) (h : Sound c n) {ring : Ring} (hr : RingOk ring) (count v : Usize) (U : U32) (round : Usize)
    (hc : n + count.val + room ring count.val + round.val + 4 < 2 ^ 32 - 2 ^ 20) :
    Program.loose c ring count v U round = ok (loose ring count v U round c) := by
  have hs := h.small
  have h1 := h.steps_le
  have h2 := h.lengths.1
  have hl : c.plan.nodes.val.length + 1 < 2 ^ 32 := by omega
  have ht : c.plan.steps.val.length + 1 < 2 ^ 32 := by omega
  have hn : (word c.plan.nodes.val.length).val = c.plan.nodes.val.length := word_val (by omega)
  have ha : (word c.plan.steps.val.length).val = c.plan.steps.val.length := word_val (by omega)
  have put (s : Step) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Step) (snoc c.plan.steps s)
      (word c.plan.steps.val.length) = ok (s, snoc c.plan.steps) := by
    rw [idxMut _ _ (by rw [ha, snoc_length _ _ ht]; omega), ha, snoc_last _ _ ht]
    congr 2; funext x; exact snoc_set _ _ _ ht
  have mark (y : Node) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Node) (snoc c.plan.nodes y)
      (word c.plan.nodes.val.length) = ok (y, snoc c.plan.nodes) := by
    rw [idxMut _ _ (by rw [hn, snoc_length _ _ hl]; omega), hn, snoc_last _ _ hl]
    congr 2; funext x; exact snoc_set _ _ _ hl
  unfold Program.loose
  simp only [lift, ringEq_eq, mod32, bind_tc_ok, shr_eq _ (word (v.val % 32)) (by rw [mod32_val]; omega), need_eq, mod32_val]
  rw [panel_eq (by exact h.terms), bind_tc_ok, need_need, need_need, need_congr c (q := (ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧
      Panel c U True ∧ c.slot.val = 0) ?_, step_eq' (by exact ht) (by exact h.kind.2), bind_tc_ok]
  · unfold loose
    generalize ((ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0) = p
    rw [← Prod.mk.eta (p := addStep _ _), uncurry_apply_pair, (((lite h).need p).step _).drawn W .Mask .All hr count ⟨by omega, by omega⟩,
      bind_tc_ok, ← Prod.mk.eta (p := drawn _ _ _ _ _ _), uncurry_apply_pair]
    simp only [drawn_fst, drawn_nodes, drawn_steps, addStep_fst, addStep_nodes, addStep_steps, need_plan, put, mark, bind_tc_ok,
      uncurry_apply_pair]
    refine congrArg ok (Prod.ext rfl (ext'' rfl rfl rfl rfl rfl rfl ?_))
    simp only [Build.need_refused, drawn_refused, addStep_refused, Admits, bare, need_plan, drawn_parties]
    tauto
  · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bit_one_iff, allTargets, mem_listed, preparers, UScalar.val_or,
      need_slot, UScalar.eq_equiv (x := c.slot), UScalar.lt_equiv]
    have e : v.val < 32 → v.val % 32 = v.val := Nat.mod_eq_of_lt
    constructor
    · rintro ⟨⟨⟨a, b⟩, d⟩, g, i⟩; exact ⟨a, ⟨b, by rwa [e b] at d⟩, g, i⟩
    · rintro ⟨a, ⟨b, d⟩, g, i⟩; exact ⟨⟨⟨a, b⟩, by rwa [e b]⟩, g, i⟩

end Refine.SeedEngine.Batch.Build.Code
