import Refine.SeedEngine.Proof.Full.Firm
import Refine.SeedEngine.Proof.Full.Runs.Stages
/-! # A run that calls build and grow accepts

Four holders open a carried wire modulo p in round 1, keep a dot in round 2, and check both lines. A second run opens a dot early. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Witness
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most need wire addNode addShown bare addStep addLine told head vec_val word_val)

def terms : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 1#usize⟩
def side : View := ⟨word 0, 0#isize, 0#isize, 1#isize⟩
def dot : Dot := ⟨side, side, 1#usize, 1#usize, 1#usize, 2#usize⟩
def c0 : Program := run terms 15#u32 false false
def c1 : Program := (given .Short 2#usize 0#usize 0#u32 c0).2
def c2 : Program := («open» (lone (some (word 0))) 15#u32 0#usize c1).2
def c3 : Program := (keepDot dot 15#u32 1#usize c2).2
def c4 : Program := (runCheck 0#usize c3).2
theorem c15 : card 15#u32 = 4 := by decide
theorem e0 : c0 = ⟨⟨terms, ⟨15#u32, 0#u32, 15#u32, 15#u32, false⟩, vec [], vec [], vec [], vec [], vec [], vec [], vec [], vec [], 0#usize, 0#usize,
    none, 0#usize, vec [], true, vec [], false, vec [], none, none⟩, 0#usize, true, false, (0#usize, 0#usize),
    ⟨false, vec [], 0#usize, 0#usize, 0#usize, vec [], (0#usize, 0#usize, 0#usize), 0#usize, 0#u64⟩, none, false, false⟩ := by
  simp [c0, run, need, Build.new, terms, Build.Within, c15]
theorem e1 : c1 = { c0 with plan.nodes := vec [⟨.Short, 2#usize, 0#usize, 0#u32, false, 0#usize, false, .Given⟩] } := by
  simp [c1, e0, given, addNode, need, snoc, slotOf]
theorem e2 : c2 = { c1 with
    plan.steps := vec [{ bare (word 1) .Open .Short 2#usize 15#u32 with form := some (lone (some (word 0))), «public» := some (word 0) }]
    plan.publics := vec [⟨.Short, 2#usize, word 1, false⟩]
    plan.lines := vec [⟨.Short, 2#usize, lone (some (word 0)), none, some (word 0), some 0#usize, ruled 1, none, vec [], 0#usize⟩] } := by
  simp [c2, e1, e0, «open», opened, sends, sent, Build.told_eq, addShown, addStep, Build.enrolled, addLine, need, snoc, head, readyOf, formWires, lone, node,
    vec_val, word_val, most, bare, terms, Shaped, Here, wire, Lies, Build.Panel, c15, Build.Within]
theorem listed0 : listed 0 = [] := by simp [listed]
def kept : Step := { bare (word 2) .Kept .Short (word 1) 15#u32 with
  form := some (lone none), mask := some (word 1), out := some (word 2), «public» := some (word 1), dot := some dot }
theorem sized : Sized c2 dot := by simp [Sized, dot, side, e2, e1, e0, wire, node, vec_val, word_val]
theorem e3 : c3 = { c2 with
    plan.nodes := vec (c2.plan.nodes.val ++ [⟨.Short, word 1, 0#usize, 0#u32, false, 0#usize, false, .Drawn (word 0) 0#usize⟩,
      ⟨.Short, word 1, word 2, 0#u32, false, 0#usize, false, .Shown⟩])
    plan.steps := vec (c2.plan.steps.val ++ [kept])
    plan.publics := vec (c2.plan.publics.val ++ [⟨.Short, word 1, word 2, false⟩])
    plan.regions := vec [⟨.Mask, .All, .Short, 0#usize, 0#u32, (0#usize, 0#usize), none, false, word 1, 0#usize⟩]
    plan.lines := vec (c2.plan.lines.val ++ [⟨.Short, word 1, lone none, some (word 2), none, some 0#usize, ruled 0, some dot, vec [], 0#usize⟩]) } := by
  have s := sized
  simp only [c3, keepDot, dotPlace, lanes, dotReady, Dotted, s, if_true]
  simp [e2, e1, e0, masked, maskedIn, drawnIn, addNodes, slotsOf, listed0, slotOf, sent, addShown, addStep, Build.enrolled, addRow, need, snoc, lone, node, vec_val,
    word_val, most, bare, terms, wire, Lies, Build.Panel, c15, Build.Within, dot, side, kept, unitOf, room, Build.room, Build.knows, Build.Admits]
theorem lines4 : uncovered (settle c3) = [0, 1] := by
  simp [uncovered, everyLine, settle, later, e3, e2, e1, e0, need, vec_val, line, List.range_succ]
theorem s3 : settle c3 = { c3 with growth.covered := vec [false, false] } := by
  simp [settle, later, e3, e2, e1, e0, need, vec_val]
theorem e4 : c4 = { c3 with
    plan.nodes := vec (c3.plan.nodes.val ++ [⟨.P26, word 4, 0#usize, 0#u32, false, 0#usize, false, .Drawn (word 1) 0#usize⟩])
    plan.regions := vec (c3.plan.regions.val ++ [⟨.Blind, .All, .Short, 0#usize, 0#u32, (0#usize, 0#usize), none, true, word 104, 0#usize⟩])
    plan.checks := vec [⟨0#usize, vec [⟨.P26, vec [word 0, word 1], vec [], word 2, vec [], vec [], false, none, word 1, word 3, vec [], vec [], false⟩], word 3,
      (word 1, word 2), (word 3, word 4), ruled 36⟩]
    growth.covered := vec [true, true] } := by
  have l := lines4
  have r : rings.filter (linesOf (settle c3).plan [0, 1] · ≠ []) = [(.Short, .P26, 26)] := by
    rw [s3]
    simp [e3, e2, e1, e0, rings, linesOf, linesIn, line, vec_val, List.filter_cons]
  simp only [c4, runCheck, l, r, mapM_cons', mapM_nil', folds]
  rw [s3]
  simp [e3, e2, e1, e0, rings, linesOf, linesIn, line, vec_val, counts, Single, eights, verdictRound, openRound, fewest, stands, most,
    lineWires, formWires, lone, nats, node, shown, word_val, dot, side, levels, lastMask, apart, addNode, need, snoc, terms, Splits, Judges, unitOf,
    room, StateT.pure, pure]
theorem accepted : (grow c4).1.isSome := by
  have : (tested (place (settle c4))).refused = false := by
    simp [tested, place, settle, later, e4, e3, e2, e1, e0, need, vec_val, Admitted, kept, bare, word_val, lone, lastRound, most]
  simp [grow, this]
theorem valid : Valid terms := by unfold Valid; simp [terms]
theorem has0 {c : Program} (h1 : 0 < c.plan.nodes.val.length) (h2 : ∀ s ∈ c.plan.steps.val, s.mask = none ∧ s.also.val = [])
    (h3 : c.plan.checks.val = []) : Has c 0 :=
  ⟨⟨h1, fun s hs _ => by simp [(h2 s hs).1]⟩, fun s hs => by simp [(h2 s hs).2], by simp [h3]⟩
theorem may4 : May c4 .grow := by
  have b0 := Built.run terms 15#u32 false false 0 valid (by norm_num)
  have b1 : Built c1 10 := b0.call (.first (.given .Short 2#usize 0#usize 0#u32)) (.inr (.inl rfl)) (by simp [Call.cost, Build.Call.cost])
    (by norm_num)
  have h1 : Has c1 0 := has0 (by simp [e1, vec_val]) (by simp [e1, e0]) (by simp [e1, e0])
  have h2 : Has c2 0 := has0 (by simp [e2, e1, vec_val]) (by simp [e2, vec_val, bare]) (by simp [e2, e1, e0])
  have b2 : Built c2 100 := b1.call (.first (.open (lone (some (word 0))) 15#u32 0#usize))
    ⟨rfl, by simp [formWires, lone], by simpa [formWires, lone, word_val] using h1⟩
    (by simp [Call.cost, Build.Call.cost, head, formWires, lone, node, e1, vec_val, word_val, Build.room, starWires]) (by norm_num)
  have b3 : Built c3 200 := b2.call (.keepDot dot 15#u32 1#usize) ⟨by simpa [dot, side, word_val] using h2, by simpa [dot, side, word_val] using h2⟩
    (by simp [Call.cost, dotCost, dot, side, wire, node, e2, e1, vec_val, word_val, room, Build.room]) (by norm_num)
  have b4 : Built c4 300000 := b3.call (.check 0#usize) trivial (by simp [Call.cost]) (by norm_num)
  exact ⟨_, b4, trivial, by simp [Call.cost]⟩
/-- The premises of the claims on runs can be met, and grow gives a plan. -/
theorem run_grows : ∃ c, May c .grow ∧ (grow c).1.isSome ∧ c.plan.checks.val ≠ [] ∧ ∃ s ∈ c.plan.steps.val, s.dot.isSome :=
  ⟨c4, may4, accepted, by simp [e4, vec_val], by simp [e4, e3, e2, e1, e0, kept, vec_val, bare]⟩

/-! ## An early place -/
def d1 : Program := (given .Short 1#usize 0#usize 0#u32 c2).2
def d2 : Program := (early side dot (word 1) 2#usize d1).2
def d3 : Program := (late (word 0) 0#usize d2).2
def d4 : Program := (runCheck 0#usize d3).2
set_option linter.unusedSimpArgs false
def g1 : {x : Program // d1 = x} := ⟨_, by
  conv_lhs => simp [d1, e2, e1, e0, given, addNode, need, snoc, slotOf, vec_val]⟩
theorem sized1 : Sized g1.1 dot ∧ Sized g1.1 (outerDot side dot (word 1)) := by
  simp [Sized, dot, side, outerDot, g1, wire, node, vec_val, word_val]
def g2 : {x : Program // d2 = x} := ⟨_, by
  have s := sized1
  conv_lhs =>
    rw [d2, g1.2]
    simp only [early, Dotted, lanes, s.1, s.2, if_true]
    simp [g1, Build.told_eq, addShown, addStep, Build.enrolled, need, snoc, vec_val, word_val, bare, wire, node, dot, side, outerDot, lone, Build.Within]⟩
theorem sized2 (p : Prop) (s v) : Sized (need { g2.1 with slot := s, growth.ahead := v } p) dot := by
  simp [Sized, dot, side, g2, wire, node, vec_val, word_val, need]
def g3 : {x : Program // d3 = x} := ⟨_, by
  have a : g2.1.growth.ahead.val[(word 0).val]! = ⟨word 1, outerDot side dot (word 1), dot, word 1, 0#usize, false, 0#u64⟩ := by
    simp [g2, vec_val, word_val, dot, side, outerDot]
  conv_lhs =>
    rw [d3, g2.2]
    simp only [late, a, keepDot, dotPlace, lanes, dotReady, Dotted, sized2, if_true]
    simp [g2, masked, maskedIn, drawnIn, addNodes, slotsOf, listed0, slotOf, sent, addShown, addStep, Build.enrolled, addRow, need, snoc, lone, node,
      vec_val, word_val, most, bare, terms, wire, step, Lies, Build.Panel, c15, Build.Within, dot, side, outerDot, unitOf, room, Build.room,
      Build.knows, Build.Admits]⟩
def g3' : {x : Program // settle g3.1 = x} := ⟨_, by
  conv_lhs => simp [settle, later, g3, need, vec_val]⟩
def g4 : {x : Program // d4 = x} := ⟨_, by
  have l : uncovered g3'.1 = [0, 1, 2] := by simp [uncovered, everyLine, g3', vec_val, line, List.range_succ]
  have r : rings.filter (linesOf g3'.1.plan [0, 1, 2] · ≠ []) = [(.Short, .P26, 26)] := by
    simp [g3', rings, linesOf, linesIn, line, vec_val, List.filter_cons]
  conv_lhs =>
    rw [d4, g3.2]
    simp only [runCheck, g3'.2, l, r, mapM_cons', mapM_nil', folds]
    simp [g3', rings, linesOf, linesIn, line, vec_val, counts, Single, eights, verdictRound, openRound, fewest, stands, most,
      lineWires, formWires, lone, nats, node, shown, word_val, levels, lastMask, apart, addNode, need, snoc, terms, Splits, Judges, unitOf,
      room, StateT.pure, pure]⟩
theorem accepted' : (grow d4).1.isSome := by
  have : (tested (place (settle d4))).refused = false := by
    rw [g4.2]
    simp [tested, place, settle, later, g4, need, vec_val, Admitted, word_val, lastRound, most, Build.Code.one_word]
  simp [grow, this]
/-- A run with an early place and a check grows. -/
theorem early_grows : ∃ c, May c .grow ∧ (grow c).1.isSome ∧ c.plan.checks.val ≠ [] ∧ ∃ s ∈ c.plan.steps.val, s.inner.isSome := by
  have b0 := Built.run terms 15#u32 false false 0 valid (by norm_num)
  have b1 : Built c1 10 := b0.call (.first (.given .Short 2#usize 0#usize 0#u32)) (.inr (.inl rfl)) (by simp [Call.cost, Build.Call.cost])
    (by norm_num)
  have h1 : Has c1 0 := has0 (by simp [e1, vec_val]) (by simp [e1, e0]) (by simp [e1, e0])
  have b2 : Built c2 100 := b1.call (.first (.open (lone (some (word 0))) 15#u32 0#usize))
    ⟨rfl, by simp [formWires, lone], by simpa [formWires, lone, word_val] using h1⟩
    (by simp [Call.cost, Build.Call.cost, head, formWires, lone, node, e1, vec_val, word_val, Build.room, starWires]) (by norm_num)
  have a1 : Built d1 110 := b2.call (.first (.given .Short 1#usize 0#usize 0#u32)) (.inr (.inl rfl)) (by simp [Call.cost, Build.Call.cost])
    (by norm_num)
  have h (w : ℕ) (hw : w < 2) : Has d1 w := by
    rw [g1.2]; simp [Has, Build.Has, g1, vec_val, hw, bare]
  have a2 : Built d2 200 := a1.call (.early side dot (word 1) 2#usize)
    (by simpa [Call.Ok, Sided, dot, side, word_val] using ⟨h 0 (by omega), h 1 (by omega)⟩)
    (by rw [g1.2]; simp [Call.cost, dotCost, dot, side, outerDot, wire, node, g1, vec_val, word_val, room, Build.room]) (by norm_num)
  have a3 : Built d3 300 := a2.call (.late (word 0) 0#usize) (by rw [Call.Ok, g2.2]; simp [g2, vec_val, word_val])
    (by rw [g2.2]; simp [Call.cost, dotCost, wire, node, g2, vec_val, word_val, room, Build.room]) (by norm_num)
  have a4 : Built d4 300000 := a3.call (.check 0#usize) trivial (by simp [Call.cost]) (by norm_num)
  exact ⟨d4, ⟨_, a4, trivial, by simp [Call.cost]⟩, accepted', by rw [g4.2]; simp [g4, vec_val], by rw [g4.2]; simp [g4, vec_val]⟩

end Refine.SeedEngine.Batch.Full.Witness
