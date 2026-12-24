import MoulinMajority.Witness.PackedCoordinator.Nine
import MoulinMajority.Witness.Runs.LiarsChance
noncomputable section
namespace MoulinMajority.Packed.CoordinatorWitness
open Classical Finset MoulinMajority Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

def NamedWalk : Prop := ∃ (B : Cheaters nine) (g : Oracles) (y : RunSummary nine) (z : GameState nine), Walks B 1 g y z ∧
  ∃ x ∈ y.2.2.1.head?, ∃ i ∈ x.2.blamed, i ∈ nine.corrupt ∧ Helps x.1 i
def PairedWalk : Prop := ∃ (B : Cheaters nine) (g : Oracles) (y : RunSummary nine) (z : GameState nine), Mild B ∧ Walks B 1 g y z ∧
  ∃ x ∈ y.2.2.1.head?, ∃ j i, {j, i} ∈ x.2.disputes ∧ j ∉ nine.corrupt ∧ Keeps x.1 j ∧ i ∈ nine.corrupt ∧ Helps x.1 i

theorem odds_of {B : Cheaters G} {n : ℕ} {g : Oracles} {y : RunSummary G} {z : GameState G} (hw : Walks B n g y z)
    {bad : RunSummary G → Prop} (hb : bad y) : 0 < odds B n bad := by
  obtain ⟨hg, hW, hrep⟩ := hw
  unfold odds
  refine Witness.chance_pos_walk _ _ g hg hW ?_
  convert Walk.pure (O := g) true using 2
  simp only [decide_eq_true_eq]
  exact ⟨hb, hrep⟩

theorem named_of (h : NamedWalk) : Named := by
  obtain ⟨B, g, y, z, hw, hb⟩ := h
  exact ⟨nine, B, 1, nine_nine, odds_of hw hb⟩

theorem paired_of (h : PairedWalk) : Paired := by
  obtain ⟨B, g, y, z, hm, hw, hb⟩ := h
  exact ⟨nine, B, 1, nine_nine, hm, odds_of hw hb⟩

end MoulinMajority.Packed.CoordinatorWitness
