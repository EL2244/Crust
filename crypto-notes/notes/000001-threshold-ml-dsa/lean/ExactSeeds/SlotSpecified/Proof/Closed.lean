import ExactSeeds.SlotSpecified.Proof.TopCounts
import ExactSeeds.SlotSpecified.Proof.TopReduces
import ExactSeeds.SlotSpecified.Proof.Core
import ExactSeeds.SlotSpecified.Proof.Cells
import ExactSeeds.SlotSpecified.Proof.Mirror
import ExactSeeds.SlotSpecified.Proof.Keyed
import ExactSeeds.SlotSpecified.Proof.Around
import ExactSeeds.SlotSpecified.Proof.Late
import ExactSeeds.SlotSpecified.Proof.Seat
import ExactSeeds.SlotSpecified.Proof.Back
import ExactSeeds.SlotBatch.Main
/-! # The steps put together, with no hypothesis left -/
namespace ExactSeeds.SlotBatch.Joined.Specified.Proof

theorem reduces : Reduces := reduces_of core filters toCells cellsMirror around toKeyed envKeeps late toSeat backIs counted
theorem unforgeable : Unforgeable := unforgeable_of reduces counted setupCalls
theorem atDesign : AtDesign := atDesign_of reduces counted setupCalls SlotBatch.atDesign
end ExactSeeds.SlotBatch.Joined.Specified.Proof
