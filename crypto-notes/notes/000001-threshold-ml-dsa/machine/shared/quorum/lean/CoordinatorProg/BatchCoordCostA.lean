import CoordinatorProg.BatchCoordTab
import Lang.LogicRefl
/-! Calls, costs and heads of the entries of the coordinator of a batch, by evaluation. -/
namespace Threshold.BatchCoordProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode

def allE : List Proc := batchEntries.map batchEntry
def plainL : List Proc := plainT.onto []
def costOf (k : Nat) : Nat := (costT.find k).getD 0
theorem calls0 : Calls plainT (part 4 (plainL ++ allE) 0) := by unfold Calls; kernel_rfl
theorem calls1 : Calls plainT (part 4 (plainL ++ allE) 1) := by unfold Calls; kernel_rfl
theorem calls2 : Calls plainT (part 4 (plainL ++ allE) 2) := by unfold Calls; kernel_rfl
theorem calls3 : Calls plainT (part 4 (plainL ++ allE) 3) := by unfold Calls; kernel_rfl
theorem calms : plainL.all (calm ·.body) = true := by decide +kernel
theorem priced : plainL.all (fun p => (costHere costOf p.body).any (· ≤ costOf (key p.head.name))) = true := by decide +kernel
theorem tops : allE.all (fun p => bareHere p.body && (costHere costOf p.body).any (· < 2 ^ 31)) = true := by decide +kernel
theorem mem_all (e : BatchEntry) : batchEntry e ∈ allE := List.mem_map_of_mem (by cases e <;> simp [batchEntries])
theorem direct_in : ∀ p ∈ plainL ++ allE, ∀ q ∈ p.body.direct, q ∈ plainL := calls_parts calls0 calls1 calls2 calls3
theorem inner : ∀ p ∈ plainL, ∀ q ∈ p.body.direct, q ∈ plainL := fun p hp => direct_in p (List.mem_append_left _ hp)
theorem outer (e : BatchEntry) : ∀ q ∈ (batchEntry e).body.direct, q ∈ plainL := direct_in _ (List.mem_append_right _ (mem_all e))
theorem batchEntry_bare (e : BatchEntry) : Moulin.noPatch true (batchEntry e).body = true ∧ (batchEntry e).body.linkable = true :=
  bare_of inner (List.all_eq_true.1 calms) _ (outer e) (Bool.and_eq_true_iff.1 (List.all_eq_true.1 tops _ (mem_all e))).1
theorem batchEntry_cost (e : BatchEntry) : ∃ n, n < 2 ^ 31 ∧ (batchEntry e).cost = some n := by
  have h := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 tops _ (mem_all e))).2
  cases c : costHere costOf (batchEntry e).body with
  | none => rw [c] at h; cases h
  | some n =>
    rw [c] at h
    obtain ⟨m, l, f⟩ := cost_of inner (List.all_eq_true.1 priced) _ (outer e) _ n c
    exact ⟨m, Nat.lt_of_le_of_lt l (of_decide_eq_true h), f⟩
end Threshold.BatchCoordProg
