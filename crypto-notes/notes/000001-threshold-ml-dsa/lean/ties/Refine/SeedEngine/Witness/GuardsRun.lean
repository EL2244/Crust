import Refine.SeedEngine.Statement.Runs
import Refine.SeedEngine.Proof.Program.Parts
/-! # A run with guards

Four holders, all of them guards, open a carried wire modulo p in round 1 under a seal, and check the line. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Guards
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card most need wire addNode addShown bare addStep addLine told head vec_val word_val)
set_option linter.unusedSimpArgs false

def terms : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 1#usize⟩
theorem c15 : card 15#u32 = 4 := by decide
theorem one_turn {α β : Type} (f : α → Makes β) (x : α) (c : Program) : [x].mapM (m := Makes) f c = ([(f x c).1], (f x c).2) := rfl
def d1 : Program := Build.guard 15#u32 false (run terms 15#u32 false false)
def d2 : Program := (given .Short 2#usize 0#usize 0#u32 d1).2
def d3 : Program := Build.seal true d2
def d4 : Program := («open» (lone (some (word 0))) 15#u32 0#usize d3).2
def d5 : Program := (runCheck 0#usize d4).2
def g3 : {x : Program // d3 = x} := ⟨_, by
  conv_lhs => simp [d3, d2, d1, run, Build.new, Build.guard, Build.seal, given, addNode, need, snoc, slotOf, vec_val, terms, Build.Within, c15]⟩
def g4 : {x : Program // d4 = x} := ⟨_, by
  conv_lhs =>
    rw [d4, g3.2]
    simp [g3, «open», opened, sends, sent, Build.told_eq, addShown, addStep, Build.enrolled, addLine, need, snoc, head, readyOf, formWires, lone,
      node, vec_val, word_val, most, bare, terms, Shaped, Here, wire, Lies, Build.Panel, c15, Build.Within]⟩
def g4' : {x : Program // settle g4.1 = x} := ⟨_, by
  conv_lhs => simp [settle, later, g4, need, vec_val]⟩
def g5 : {x : Program // d5 = x} := ⟨_, by
  have l : uncovered g4'.1 = [0] := by simp [uncovered, everyLine, g4', vec_val, line, List.range_succ]
  have r : rings.filter (linesOf g4'.1.plan [0] · ≠ []) = [(.Short, .P26, 26)] := by
    simp [g4', rings, linesOf, linesIn, line, vec_val, List.filter_cons]
  conv_lhs =>
    rw [d5, g4.2]
    simp only [runCheck, g4'.2, l, r, one_turn, folds]
    simp [g4', rings, linesOf, linesIn, line, vec_val, counts, Single, eights, verdictRound, openRound, fewest, stands, most,
      lineWires, formWires, lone, nats, node, shown, word_val, levels, lastMask, apart, addNode, need, snoc, terms, Splits, Judges, unitOf,
      room, StateT.pure, pure]⟩
theorem may : May d5 .grow := by
  have b0 := Built.run terms 15#u32 false false 0 (by unfold Valid; simp [terms]) (by norm_num)
  have b1 : Built d1 1 := b0.call (.first (.guard 15#u32 false)) trivial (by simp [Call.cost, Build.Call.cost]) (by norm_num)
  have b2 : Built d2 10 := b1.call (.first (.given .Short 2#usize 0#usize 0#u32)) (.inr (.inl rfl)) (by simp [Call.cost, Build.Call.cost])
    (by norm_num)
  have b3 : Built d3 11 := b2.call (.first (.seal true)) trivial (by simp [Call.cost, Build.Call.cost]) (by norm_num)
  have h : Has d3 0 := by rw [g3.2]; simp [Has, Build.Has, g3, vec_val]
  have b4 : Built d4 100 := b3.call (.first (.open (lone (some (word 0))) 15#u32 0#usize))
    ⟨rfl, by simp [formWires, lone], by simpa [formWires, lone, word_val] using h⟩
    (by rw [g3.2]; simp [Call.cost, Build.Call.cost, head, formWires, lone, node, g3, vec_val, word_val, Build.room, starWires]) (by norm_num)
  have b5 : Built d5 300000 := b4.call (.check 0#usize) trivial (by simp [Call.cost]) (by norm_num)
  exact ⟨_, b5, trivial, by simp [Call.cost]⟩
/-- grow accepts a run with guards, a check and a sealed place. -/
theorem grows : ∃ c, May c .grow ∧ ∃ P ∈ (grow c).1, P.checks.val ≠ [] ∧ guards P = preparers P ∧ ∃ p < P.steps.val.length, Sealed P p := by
  have ok : (tested (place (settle d5))).refused = false := by
    rw [g5.2]
    simp [tested, place, settle, later, g5, need, vec_val, Admitted, word_val, lastRound, most]
  refine ⟨d5, may, (grow d5).2.plan, by simp [grow, ok], ?_⟩
  simp only [grow, ok, Bool.false_eq_true, if_false]
  rw [g5.2]
  simp [tested, place, settle, later, turned, g5, need, vec_val, word_val, guards, preparers, Sealed, nats]

end Refine.SeedEngine.Batch.Full.Guards
