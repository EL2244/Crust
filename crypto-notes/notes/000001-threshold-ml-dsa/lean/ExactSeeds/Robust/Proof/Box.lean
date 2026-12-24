import ExactSeeds.Robust.Proof.BoxHop
/-! From hidden words and blinds to drawn messages and entries. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine Setup

theorem hopBox_of (words : RobustTools.Words) (tallies : RobustTools.Tallies) : HopBox := Box.hopBox words tallies
end ExactSeeds.Robust.Proof
