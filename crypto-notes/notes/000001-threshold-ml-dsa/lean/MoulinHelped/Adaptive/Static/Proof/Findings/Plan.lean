-- Counterpart under static corruption: `MoulinHelped.Proof.Findings.Plan`.
import MoulinHelped.Adaptive.Static.Proof.FlowBase
import MoulinHelped.Adaptive.Static.Proof.Packed.SumThin
import MoulinHelped.Adaptive.Static.Proof.Programs.Plan
open Common Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Find
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

variable (t : Task G)
def _root_.MoulinHelped.Adaptive.Task.SharesKeys (i j : Party G) : Prop := j ∈ t.parties.erase i ∧ (i ∈ t.dealers ∨ j ∈ t.dealers ∨ t.slots ≠ 0)
variable (o : Party G → PartyState G)
structure Agree : Prop where
  keys : ∀ i ∈ t.parties, ∀ j, t.SharesKeys i j → (o i).streams j = ((o j).streams i).swap
  handed : ∀ b, ∀ i ∈ t.parties, ∀ j ∈ t.parties, (o j).received b i = t.plan.entry t i (o i) b j
def totals : Dealt := fun b n => (MoulinMajority.through G.point (t.core b) (fun j => t.plan.points t j (o j) b) 0 n).1
end MoulinHelped.Adaptive.Find
