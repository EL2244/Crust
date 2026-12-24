import ExactSeeds.SlotRuns.Proof.BoxHop
import ExactSeeds.SlotRuns.Proof.BoxTests
/-! The host of pads and covers, and the first hop. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup

theorem boxLe : BoxLe := Box.boxLe
theorem hopBox : HopBox := hopBox_of boxLe
end ExactSeeds.SlotRuns.Proof
