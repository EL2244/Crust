import ExactSeeds.Shares.Proof.BoxHop
import ExactSeeds.Shares.Proof.BoxTests
/-! The host of pads, and the first hop. -/
noncomputable section
namespace ExactSeeds.Shares.Proof
open Classical Finset Function Common Engine Setup

theorem boxLe : BoxLe := Box.boxLe
theorem hopBox : HopBox := hopBox_of boxLe
end ExactSeeds.Shares.Proof
