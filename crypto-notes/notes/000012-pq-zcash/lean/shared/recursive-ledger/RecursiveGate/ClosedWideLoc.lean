import RecursiveGate.ClosedWideEnd
import RecursiveGate.Ends
/-! The closed instance with wide members meets the premise Gt.Loc on one log, the honest provers' real calls. No premise but the two tests. -/
set_option linter.deprecated false
namespace RecursiveGate
open TowerField List RecursiveVerifier RecursiveVerifier.NodeText RecursiveVerifier.WholeMessageStep _root_.GenericNodeText RootCheck HonestCodewords LedgerRules.RecursiveRows
open CompiledCircuits (realC)
attribute [local irreducible] Vf slots blkC msgC Obj.pre Obj.m in
theorem blkW {h c mem R V X U cap nar a n ob ix st j} (i : instOk h c mem R V X U cap nar a n ob ix st = true) (u : j < n) : ∀ y ∈ blkC (cap (ob j).id) (nar (ob j).id (ob j).w), mem y = true := by
  simp only [instOk, par_eq, Array.all_eq_true_iff_forall_mem, Array.forall_mem_map, Array.mem_range, id, oneI, Bool.and_eq_true] at i; exact all_eq_true.1 (i j u).1.2
attribute [local irreducible] shOf LedgerRules.BackendDecider.CarryBlocks.rdW instOk honJ name RootCheck.calls Obj.m RootCheck.head walkX clW Calls inE Gt.V treeW asg xof cF Rg.Named Rg.Acc
theorem closedW_loc {g : Gt} {n F E find ix r o one many blk a ws} (t : g.ok = true) (h : closedW g n F E find ix r o one many blk a ws = true) : let Cs := Calls (treeW g.R F) E find; let h := xof realC
    g.Loc (g.Blocks Cs) (WB realC Cs) (calls h g.R g.V (F 0).e o r one many blk a ws) (name h g.R g.V (F 0).e o r one many blk a ws) := by
  have i : clW g.R g n F E find ix r o one many blk a ws = true := by simp only [closedW, memo_eq] at h; exact h
  simp only [clW, Bool.and_eq_true] at i
  obtain ⟨b, c, d, e⟩ := closedW_ok (Ex := g.Blocks (Calls (treeW g.R F) E find)) t h fun j u y ⟨_, _, _, k, l, p, q⟩ => cu_of y ▸ inE_ok (blkW i.1.2 u y (mem_filterMap.2 ⟨k, mem_range.2 l, (if_pos p).trans (congrArg some q.symm)⟩))
  rw [cF_eq] at c d e; exact ⟨b, c, fun _ => ⟨_, _, d, e⟩⟩
#print axioms closedW_loc
end RecursiveGate
