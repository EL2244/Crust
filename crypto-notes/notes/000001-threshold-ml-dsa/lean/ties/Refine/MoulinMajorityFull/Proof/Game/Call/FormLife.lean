import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Refine.MoulinMajorityFull.Proof.Game.Field
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Selection.PickSpec
noncomputable section
namespace MoulinMajority.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {p : Selector G}

theorem pick_sorted {ρ} {y : Search G} {S : List (Party G)} (h : (p.pick ρ y).2 = some S) : S = S.toFinset.sort (· ≤ ·) := by
  have both : S.Nodup ∧ S.Pairwise (· ≤ ·) := by
    obtain ⟨j, U, -, -, -, e⟩ := pick_spec h
    rw [e]; split_ifs
    exacts [⟨sort_nodup .., pairwise_sort ..⟩, ⟨(sort_nodup ..).sublist (List.take_sublist ..), (pairwise_sort ..).sublist (List.take_sublist ..)⟩]
  exact ((List.toFinset_sort _ both.1).2 both.2).symm
end MoulinMajority.ByteBlame.Road
