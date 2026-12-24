import MoulinHelped.Witness.Runs.Spec
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

def Fits (z : Play G) (s : Finset (Party G)) (f : ℕ) (key : KeyInfo) : Prop :=
  ∃ c : ℕ → Vals, ∀ j ∈ s, ∀ v, (j, key, v) ∈ z.2.1.stored → v = curve f c (G.point j)

def Room (z : Play G) (t : Task G) : Prop := z.1.runs.length + #(t.parties ∪ t.receivers) ≤ G.maxRuns ∧
  z.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) = 0 ∧ ∀ I ∈ z.1.tables.map (·.1), I.1 ≠ t

end MoulinHelped.Witness
