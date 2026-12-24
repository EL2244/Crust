import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.PostPut
import MoulinMajority.Witness.PackedCoordinator.Spec
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinMajority Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Base.Four.Wit.Walk (Walk)

def nine0 : Setup := Setup.mk 9 64 1 1 1 32 ∅ (fun _ => 0) (fun j => j.val + 1) (fun _ => 7) (fun _ => .c32)

def LoadsWalk : Prop := ∃ (B : Cheaters nine0) (g : Oracles) (y : RunSummary nine0) (z : GameState nine0) (K : ℕ), NoStarts B ∧
  Walks B 1 g y z ∧
  y.2.2.1 = [] ∧ ∀ j ∈ (pack y.1 K : Task nine0).signers \ nine0.corrupt,
    ∃ a ∈ z.2.runs, a.party = j ∧ a.transcript.task = (pack y.1 K : Task nine0).afterCommit ∧ (∃ p, a.result = some (some p)) ∧
      ∃ b ∈ z.1.runs, b.party = j ∧ b.transcript.task = pack y.1 K ∧ b.result.isSome ∧ b.transcript.afterCommit.past <:+ a.transcript.past

theorem nine0_ok : nine0.Ok := by
  refine ⟨fun j => ⟨by simp [nine0], by simp only [nine0]; omega⟩, fun ρ => ⟨?_, (card_le_card inter_subset_right).trans (by simp [nine0]), ?_⟩⟩
  · intro a _ b _ hab
    show a.val + 1 < b.val + 1
    have : a.val < b.val := hab
    omega
  · by_cases h : ρ = 0
    · subst h; right
      have hon : nine0.members 0 = univ := by ext j; simp [Setup.members, nine0]
      rw [hon]; refine ⟨by simp [nine0], ?_, rfl⟩
      show nine0.threshold 0 ≤ #(univ : Finset (Fin 9)); simp [nine0]
    · left
      apply Finset.eq_empty_of_forall_notMem; intro j hj
      rw [Setup.members, Finset.mem_filter] at hj
      exact h hj.2.symm

theorem nine0_nine : Nine nine0 := ⟨nine0_ok, rfl, by ext j; simp [Setup.members, nine0], by simp [nine0], fun i hi => absurd hi (Finset.notMem_empty i)⟩

theorem loads_of (h : LoadsWalk) : Loads := by
  obtain ⟨B, g, y, z, K, hns, hw, hy, hk⟩ := h
  exact ⟨nine0, B, 1, g, y, z, K, nine0_nine, hns, hw, hy, hk⟩
end MoulinMajority.Packed.CoordinatorWitness.Run
