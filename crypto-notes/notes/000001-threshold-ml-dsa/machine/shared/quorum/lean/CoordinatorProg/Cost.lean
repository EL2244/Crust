import CoordinatorProg.Tab
import CoordinatorProg.Entry
import Lang.LogicRefl
/-! Calls, costs and heads of the entries of the coordinator, by evaluation. -/
namespace Threshold.CoordinatorProg
open Threshold.Lang Threshold.Lang.Kit Threshold.JCode

def allE : List Proc := phaseEntries.map phaseEntry
def plainL : List Proc := plainT.onto []
def costOf (k : Nat) : Nat := (costT.find k).getD 0
theorem calls : Calls plainT (plainL ++ allE) := by unfold Calls; kernel_rfl
theorem calms : plainL.all (calm ·.body) = true := by decide +kernel
theorem priced : plainL.all (fun p => (costHere costOf p.body).any (· ≤ costOf (key p.head.name))) = true := by decide +kernel
theorem tops : allE.all (fun p => bareHere p.body && (costHere costOf p.body).any (· < 2 ^ 24)) = true := by decide +kernel
theorem mem_all (e : PhaseEntry) : phaseEntry e ∈ allE := List.mem_map_of_mem (by cases e <;> decide)
theorem direct_in : ∀ p ∈ plainL ++ allE, ∀ q ∈ p.body.direct, q ∈ plainL := fun p hp q hq =>
  Tr.found calls q (List.mem_flatMap.2 ⟨p, hp, hq⟩)
theorem inner : ∀ p ∈ plainL, ∀ q ∈ p.body.direct, q ∈ plainL := fun p hp => direct_in p (List.mem_append_left _ hp)
theorem outer (e : PhaseEntry) : ∀ q ∈ (phaseEntry e).body.direct, q ∈ plainL := direct_in _ (List.mem_append_right _ (mem_all e))
theorem phaseEntry_bare (e : PhaseEntry) : Moulin.noPatch true (phaseEntry e).body = true ∧ (phaseEntry e).body.linkable = true :=
  bare_of inner (List.all_eq_true.1 calms) _ (outer e) (Bool.and_eq_true_iff.1 (List.all_eq_true.1 tops _ (mem_all e))).1
theorem phaseEntry_cost (e : PhaseEntry) : ∃ n, n < 2 ^ 24 ∧ (phaseEntry e).cost = some n := by
  have h := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 tops _ (mem_all e))).2
  cases c : costHere costOf (phaseEntry e).body with
  | none => rw [c] at h; cases h
  | some n =>
    rw [c] at h
    obtain ⟨m, l, f⟩ := cost_of inner (List.all_eq_true.1 priced) _ (outer e) _ n c
    exact ⟨m, Nat.lt_of_le_of_lt l (of_decide_eq_true h), f⟩
theorem phaseEntry_fits (e : PhaseEntry) (a b c d f g : Nat) : (phaseEntry e).head.fits 0 [a, b, c, d, f, g] = true := by cases e <;> rfl
theorem coordinator_cost : ∀ p ∈ [coordinator.open, coordinator.take, coordinator.next, coordinator.call, claims], ∃ n, n < 2 ^ 24 ∧ p.cost = some n := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨phaseEntry_cost _, phaseEntry_cost _, phaseEntry_cost _, phaseEntry_cost _, phaseEntry_cost _⟩
theorem disputeCoord_cost : ∀ p ∈ [disputeCoord.open, disputeCoord.take, disputeCoord.next, disputeCoord.call], ∃ n, n < 2 ^ 24 ∧ p.cost = some n := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨phaseEntry_cost _, phaseEntry_cost _, phaseEntry_cost _, phaseEntry_cost _⟩
end Threshold.CoordinatorProg
