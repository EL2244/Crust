import ExactSeeds.Specified.Proof.TopCounts
import ExactSeeds.Specified.Proof.TopReduces
import ExactSeeds.Specified.Proof.Core
import ExactSeeds.Specified.Proof.Cells
import ExactSeeds.Specified.Proof.Mirror
import ExactSeeds.Specified.Proof.Keyed
import ExactSeeds.Specified.Proof.Around
import ExactSeeds.Specified.Proof.Late
import ExactSeeds.Specified.Proof.Seat
import ExactSeeds.Specified.Proof.Back
import ExactSeeds.Joined.Main
/-! # The steps put together, with no hypothesis left -/
namespace ExactSeeds.Joined.Specified.Proof

theorem reduces : Reduces := reduces_of core filters toCells cellsMirror around toKeyed envKeeps late toSeat backIs counted
theorem unforgeable : Unforgeable := unforgeable_of reduces counted setupCalls
theorem atDesign : AtDesign := atDesign_of reduces counted setupCalls Joined.at_design
end ExactSeeds.Joined.Specified.Proof
