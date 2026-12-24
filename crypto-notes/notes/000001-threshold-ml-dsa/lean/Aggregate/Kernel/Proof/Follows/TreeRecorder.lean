import Aggregate.Kernel.Proof.Fast.TreeRecorder
import Aggregate.Kernel.Proof.Follows.TreeCore
import Aggregate.Kernel.Proof.Follows.Whole

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Aggregate.Iop.Fidelity.Kernel

variable {R : Type} [Add R] [Mul R] [Ck R] {O : Ops R} {lb : R → Nat → R} {c : Tree.Rec.Size}

theorem kind_eq (c : Tree.Rec.Size) : Fast.Rules.kind c = c.kind := by
  rw [Fast.Rules.kind, funfrob_fun, fcantor_eq]; rfl

theorem sim_Tree_child {i} : Sim (Tree.Rec.child O c i) (Fast.Rules.child O c i) := by
  unfold Tree.Rec.child Fast.Rules.child
  simp only [eq_salt, kind_eq]
  exact Sim.bind sim_Core_core fun _ => Sim.pure _

theorem sim_Tree_wholeWrap : Sim (Tree.Rec.wholeWrap O lb c) (Fast.Rules.wholeWrap O lb c) := by
  unfold Tree.Rec.wholeWrap Fast.Rules.wholeWrap
  refine sim_Rules_wrapCircuit (fun _ _ _ => ?_) fun _ _ _ => sim_Core_foldAll
  unfold All.verifyRing Fast.Near.verify; simp only [eq_salt]; exact sim_Top_verify sim_parts

theorem sim_Tree_wholeJoin : Sim (Tree.Rec.wholeJoin O c) (Fast.Rules.wholeJoin O c) :=
  sim_Rules_joinCircuit (fun _ => sim_Tree_child) fun _ _ _ => sim_Core_foldAll

theorem sim_Tree_wholeOuter {k} : Sim (Tree.Rec.wholeOuter O c k) (Fast.Rules.wholeOuter O c k) :=
  sim_Rules_outerCircuit (fun _ => sim_Tree_child) fun _ _ _ => sim_Core_foldAll

end Aggregate.Iop.Fidelity.Kernel
