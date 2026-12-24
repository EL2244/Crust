import Refine.SeedEngine.Witness.Runs
/-! # A batch modulo p that calls build and finish accepts

Four holders with two slots. After follow, holder 0 enters a bit, and the bit is tied to a source modulo p. A dot squares the source,
a pick takes the bit, and an open place adds the source and one in the second slot. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Witness
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most need wire addNode addShown bare addStep addLine told head vec_val word_val one)

def twoSlots : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 2#usize⟩
def b0 : Program := follow (Build.new twoSlots ⟨15#u32, 0#u32, 15#u32, 15#u32, false⟩)
def b1 : Program := (input 0#usize .Bit 1#usize 1#usize b0).2
def b2 : Program := (source .All .Short 1#usize b1).2
def b3 : Program := (tieParts [word 2] b2).2
def b4 : Program := numbers 0#usize [(word 1, 1#u32)] (.Direct (word 0) 1#u32) b3
theorem one0 : one 0#usize = 1#u32 := by decide
theorem one0' : one (word 0) = 1#u32 := by rw [Build.Code.zero_word, one0]
theorem listed15 : listed 15 = [0, 1, 2, 3] := by decide
theorem c0' : card 0#u32 = 0 := by decide
theorem f0 : b0 = ⟨⟨twoSlots, ⟨15#u32, 0#u32, 15#u32, 15#u32, false⟩, vec [], vec [], vec [], vec [], vec [], vec [], vec [], vec [], 0#usize, 0#usize,
    none, 0#usize, vec [], false, vec [], false, vec [], none, none⟩, 0#usize, true, true, (0#usize, 0#usize),
    ⟨false, vec [], 0#usize, 0#usize, 0#usize, vec [], (0#usize, 0#usize, 0#usize), 0#usize, 0#u64⟩, none, false, false⟩ := by
  simp [b0, follow, Build.new, twoSlots, Build.Within, c15]
theorem f4 : b4 = { b0 with
    plan.nodes := vec [⟨.Bit, 1#usize, 0#usize, 1#u32, false, 0#usize, false, .Drawn (word 0) 0#usize⟩,
      ⟨.Bit, 1#usize, 1#usize, 1#u32, false, 0#usize, false, .Shown⟩, ⟨.Short, 1#usize, 0#usize, 0#u32, false, 0#usize, false, .Drawn (word 1) 0#usize⟩]
    plan.steps := vec [{ bare 1#usize (.Input 0#usize) .Bit 1#usize 1#u32 with
      mask := some (word 0), out := some (word 1), «public» := some (word 0) }]
    plan.publics := vec [⟨.Bit, 1#usize, 1#usize, false⟩]
    plan.regions := vec [⟨.Mask, .Known 0#usize 0#u32, .Word, 0#usize, 0#u32, (0#usize, 0#usize), none, false, word 1, 0#usize⟩,
      ⟨.Source, .All, .Short, 0#usize, 0#u32, (0#usize, 0#usize), none, false, word 1, 0#usize⟩]
    plan.ties := vec [vec [word 2]]
    plan.numbers := vec [⟨0#usize, word 1, vec [(word 1, 1#u32)], .Direct (word 0) 1#u32, word 1⟩] } := by
  simp [b4, b3, b2, b1, f0, input, entered, masked, maskedIn, source, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, need, snoc,
    node, vec_val, word_val, bare, twoSlots, wire, Build.Within, unitOf, room, Build.room, Build.knows, Build.Admits, one0, c0', tieParts,
    numbers, modulusOf, ShortTie, sides, nats, Build.countOf, tied, List.range_succ, Build.Code.one_word]
def square : Dot := ⟨⟨word 2, 0#isize, 0#isize, 0#isize⟩, ⟨word 2, 0#isize, 0#isize, 0#isize⟩, 1#usize, 1#usize, 1#usize, 1#usize⟩
def b5 : Program := (keepDot square 15#u32 0#usize b4).2
def b6 : Program := (picks 1#usize 0#usize b5).2
def b7 : Program := (pick [word 1] (word 2) b6).2
def b8 : Program := Build.turnTo 1#usize b7
def b9 : Program := (source .All .Short 1#usize b8).2
def bz : Program := (openParts [word 2, word 6] 15#u32 0#usize b9).2
set_option linter.unusedSimpArgs false
def g5 : {x : Program // b5 = x} := ⟨_, by
  have s : Sized b4 square := by simp [Sized, square, f4, wire, node, vec_val, word_val]
  conv_lhs =>
    simp only [b5, keepDot, dotPlace, lanes, dotReady, Dotted, s, if_true]
    simp [f4, f0, twoSlots, square, sent, lone, node, wire, most, Lies, Whole, Build.Panel, c15, masked, maskedIn, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, addRow, need, snoc, vec_val, word_val, bare,
      Build.Within, unitOf, room, Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def g7 : {x : Program // b7 = x} := ⟨_, by
  conv_lhs =>
    rw [b7, b6, g5.2]
    simp [g5, picks, pick, shown, node, wire, most, Build.IsBits, Build.Here, Build.slotOf, masked, maskedIn, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, addRow, need, snoc, vec_val, word_val, bare,
      Build.Within, unitOf, room, Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def g9 : {x : Program // b9 = x} := ⟨_, by
  conv_lhs =>
    rw [b9, b8, g7.2]
    simp [g7, Build.turnTo, source, masked, maskedIn, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, addRow, need, snoc, vec_val, word_val, bare,
      Build.Within, unitOf, room, Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def gz : {x : Program // bz = x} := ⟨_, by
  conv_lhs =>
    rw [bz, g9.2]
    simp [g9, openParts, Build.told_eq, lone, node, wire, most, Whole, Build.Panel, c15, masked, maskedIn, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, addRow, need, snoc, vec_val, word_val, bare,
      Build.Within, unitOf, room, Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
theorem owners : Build.ownersOf (Build.opening gz.1).plan = [0] := by
  have : ∀ j, (∃ n ∈ (Build.opening gz.1).plan.numbers.val, n.owner.val % 32 = j) ↔ 0 = j := by simp [Build.opening, gz, vec_val]
  simp only [Build.ownersOf, this]
  decide
theorem after : Build.afterOf (Build.opening gz.1).plan = 1 := by simp [Build.afterOf, Build.opening, gz, vec_val, word_val, node, most]
theorem pairs : [0, 1].filter (Deals (Build.opening gz.1).plan 0) = [1] := by simp [Deals, Build.opening, gz, vec_val, word_val]
theorem depth10 : Nat.clog 2 960 = 10 := by decide
/-! The stages of finish, each with its value. -/
def t0 : {x : Program // Build.opening gz.1 = x} := ⟨_, by
  conv_lhs => simp [Build.opening, gz, vec_val]⟩
def t1 : {x : _ × Program // firstSums 0 1 t0.1 = x} := ⟨_, by
  conv_lhs => simp [t0, firstSums, source, input, entered, one0, c0', masked, maskedIn, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, need, snoc, vec_val, word_val, bare, Build.Within, unitOf, room,
    Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def t2 : {x : _ × Program // coin 1 t1.1.2 = x} := ⟨_, by
  conv_lhs => simp [t1, coin, source, opened, sends, sent, Build.told_eq, addLine, head, readyOf, formWires, lone, most, Shaped, Here, Lies, Build.Panel, c15,
    node, wire, Whole, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, need, snoc, vec_val, word_val, bare, Build.Within, unitOf, room,
    Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def t3 : {x : _ × Program // secondSums 1 t1.1.1 t2.1.2 = x} := ⟨_, by
  conv_lhs => simp [t1, t2, secondSums, Build.told_eq, input, entered, one0, c0', masked, maskedIn, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, need, snoc, vec_val, word_val, bare, Build.Within, unitOf, room,
    Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def t4 : {x : _ × Program // coin 3 t3.1.2 = x} := ⟨_, by
  conv_lhs => simp [t3, coin, source, opened, sends, sent, Build.told_eq, addLine, head, readyOf, formWires, lone, most, Shaped, Here, Lies, Build.Panel, c15,
    node, wire, Whole, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, need, snoc, vec_val, word_val, bare, Build.Within, unitOf, room,
    Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def t5 : {x : _ × Program // dealer 1 [t3.1.1] 0 t4.1.2 = x} := ⟨_, by
  conv_lhs => simp [t3, t4, dealer, given, entered, addLine, lone, Build.upto, depth10, one0, c0', masked, maskedIn, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, need, snoc, vec_val, word_val, bare, Build.Within, unitOf, room,
    Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def t6 : {x : Program // weigh { t5.1.2 with plan.link := some ⟨word 1, .make 2#usize [t2.1.1, t4.1.1], vec [t5.1.1]⟩ } = x} := ⟨_, by
  conv_lhs => simp [t5, weigh, formed, need, vec_val, word_val, most, readyOf, formWires, Shaped, Here, head, node, wire, slotOf]⟩
def t7 : {x : Program // check 0 t6.1 (.Bit, .K, 256) = x} := ⟨_, by
  conv_lhs => simp [t6, check, levels, lastMask, eights, linesIn, everyLine, line, Tests, ShortTie, sides, nats, allTargets, preparers, listed15, apart, node,
    mapM_cons', mapM_nil', List.range'_succ, Splits, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, need, snoc, vec_val, word_val, bare, Build.Within, unitOf, room,
    Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def t8 : {x : Program // check 0 t7.1 (.Residue, .F, 11) = x} := ⟨_, by
  conv_lhs => simp [t7, check, levels, lastMask, eights, linesIn, everyLine, line, Tests, ShortTie, sides, nats, allTargets, preparers, listed15, apart, node,
    mapM_cons', mapM_nil', List.range'_succ, Splits, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, need, snoc, vec_val, word_val, bare, Build.Within, unitOf, room,
    Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
def t9 : {x : Program // check 0 t8.1 (.Short, .P26, 26) = x} := ⟨_, by
  conv_lhs => simp [t8, check, levels, lastMask, eights, linesIn, everyLine, line, Tests, ShortTie, sides, nats, allTargets, preparers, listed15, apart, node,
    mapM_cons', mapM_nil', List.range'_succ, Splits, drawn, drawnIn, addNodes, slotsOf, listed0, slotOf, addShown, addStep, Build.enrolled, addNode, need, snoc, vec_val, word_val, bare, Build.Within, unitOf, room,
    Build.room, Build.knows, Build.Admits, Build.Code.zero_word, List.range_succ]⟩
theorem passes : (closed gz.1).refused = false := by
  have t : gz.1.plan.ties.val ≠ [] := by simp [gz, vec_val]
  have m : most (rings.map fun R => (eights t6.1.plan (everyLine t6.1.plan) R).length) = 0 := by simp [t6, rings, eights, most]
  simp only [closed, if_pos t, link, owners, after, List.flatMap_cons, List.flatMap_nil, pairs, List.map_cons, List.map_nil, List.append_nil,
    mapM_cons', mapM_nil']
  simp only [t0.2, t1.2, t2.2, t3.2, Nat.reduceAdd, t4.2, t5.2]
  erw [t6.2]
  rw [checked, m]
  simp only [rings, List.foldl_cons, List.foldl_nil]
  rw [t7.2, t8.2, t9.2]
  simp [t9, ending, need, Build.roundsOf, vec_val, word_val, most]
/-- The premise of the claim on finish can be met, and finish gives a plan. -/
theorem plain_passes : ∃ c n, c.plan.seals = none ∧ Built c n ∧ (finish c).isSome ∧ c.plan.terms.slots.val = 2 ∧ (∃ i, Tests c.plan .P26 i) ∧
    (∃ s ∈ c.plan.steps.val, s.dot.isSome) ∧ (∃ s ∈ c.plan.steps.val, s.parts.val ≠ []) ∧ ∃ x ∈ c.plan.nodes.val, ∃ l p, x.op = .Pick l p := by
  have v : Valid twoSlots := by unfold Valid; simp [twoSlots]
  have a0 : Built b0 1 := (Built.new twoSlots _ 0 v (.inr rfl) (by norm_num)).call .follow trivial le_rfl (by norm_num)
  have a1 : Built b1 20 := a0.call (.first (.input 0#usize .Bit 1#usize 1#usize)) (.inl (.inl rfl))
    (by simp [Call.cost, Build.Call.cost, room, Build.room]) (by norm_num)
  have a2 : Built b2 30 := a1.call (.first (.source .All .Short 1#usize)) (.inr (.inl rfl)) (by simp [Call.cost, Build.Call.cost, room, Build.room])
    (by norm_num)
  have h (w : ℕ) (hw : w = 1 ∨ w = 2) : Has b4 w := by
    rcases hw with rfl | rfl <;> simp [Has, Build.Has, f4, f0, vec_val, word_val, bare]
  have n : (wire b4 (word 2)).count.val = 1 := by simp [wire, node, f4, vec_val, word_val]
  have a3 : Built b3 40 := a2.call (.tieParts [word 2]) (by simpa [Call.Ok, word_val] using (show Has b2 2 from h 2 (.inr rfl)))
    (by simp [Call.cost, show (wire b2 (word 2)).count.val = 1 from n]) (by norm_num)
  have a4 : Built b4 60 := a3.call (.first (.numbers 0#usize [(word 1, 1#u32)] (.Direct (word 0) 1#u32)))
    ⟨by simpa [word_val] using (show Has b3 1 from h 1 (.inl rfl)), nofun, by
      show (word 0).val < b4.plan.ties.val.length
      simp [f4, vec_val, word_val]⟩ (by simp [Call.cost, Build.Call.cost]) (by norm_num)
  have a5 : Built b5 100 := a4.call (.keepDot square 15#u32 0#usize) (by simpa [Call.Ok, Sided, square, word_val] using h 2 (.inr rfl))
    (by simp [Call.cost, dotCost, square, wire, node, f4, vec_val, word_val, room, Build.room]) (by norm_num)
  have a6 : Built b6 110 := a5.call (.picks 1#usize 0#usize) trivial (by simp [Call.cost]) (by norm_num)
  have a7 : Built b7 120 := a6.call (.pick [word 1] (word 2))
    (by rw [b6, g5.2]; simp [Call.Ok, Has, Build.Has, picks, addShown, snoc, g5, vec_val, word_val, IsPicks, shown])
    (by rw [b6, g5.2]; simp [Call.cost, picks, addShown, wire, node, g5, vec_val, word_val]) (by norm_num)
  have a8 : Built b8 130 := a7.call (.first (.turnTo 1#usize)) (by rw [g7.2]; simp [Call.Ok, Build.Call.Ok, g7])
    (by simp [Call.cost, Build.Call.cost]) (by norm_num)
  have a9 : Built b9 140 := a8.call (.first (.source .All .Short 1#usize)) (.inr (.inl rfl))
    (by simp [Call.cost, Build.Call.cost, room, Build.room]) (by norm_num)
  have az : Built bz 160 := a9.call (.openParts [word 2, word 6] 15#u32 0#usize)
    (by rw [g9.2]; simp [Call.Ok, Has, Build.Has, g9, vec_val, word_val])
    (by rw [g9.2]; simp [Call.cost, wire, node, g9, vec_val, word_val]) (by norm_num)
  rw [gz.2] at az
  refine ⟨_, _, by simp [gz], az, ?_, by simp [gz], ⟨0, by simp [Tests, ShortTie, sides, nats, node, gz, vec_val, word_val]⟩, by simp [gz, vec_val],
    by simp [gz, vec_val], by simp [gz, vec_val]⟩
  rw [finish, if_pos ⟨by simp [gz], by simp [gz], by simp [Tests, Deals, ShortTie, sides, nats, node, gz, vec_val, word_val],
    by simp [Tests, Deals, ShortTie, sides, nats, node, gz, vec_val, word_val], passes,
    .inr (.inl (by simp [gz, vec_val]))⟩]
  rfl
theorem batch_passes : ∃ c n, Built c n ∧ (finish c).isSome ∧ c.plan.terms.slots.val = 2 ∧ (∃ i, Tests c.plan .P26 i) ∧
    (∃ s ∈ c.plan.steps.val, s.dot.isSome) ∧ (∃ s ∈ c.plan.steps.val, s.parts.val ≠ []) ∧ ∃ x ∈ c.plan.nodes.val, ∃ l p, x.op = .Pick l p :=
  plain_passes.imp fun _ h => h.imp fun _ h => h.2

end Refine.SeedEngine.Batch.Full.Witness
