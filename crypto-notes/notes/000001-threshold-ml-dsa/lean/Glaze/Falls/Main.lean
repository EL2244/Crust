import Glaze.Falls.Proof.Blind
import Glaze.Falls.Proof.Samples
/-! # Glaze on a lasting engine key under falls, late pads, rows and samples: the theorems -/
namespace Glaze.Falls.Main

/-- Edges that an opening reads in new variables follow the simulator of zero sums. -/
theorem pads : Pads.Claim := Pads.claim
/-- A cover is fixed by its first values and its sum. -/
theorem covers : Rows.CoverClaim := Rows.coverClaim
/-- The missing leaves can be written at the fall. -/
theorem rows : Rows.Claim := Rows.claim
/-- Late pads and rows in one game. -/
theorem joined : Joined.Claim := Joined.claim
/-- What the ideal system reads. -/
theorem blind : Joined.BlindClaim := Joined.blindClaim
/-- Few lists of values fit fixed samples. -/
theorem samples : Samples.Claim := Samples.claim
/-- The figures for 36 and 38 proofs. -/
theorem figures : Samples.Figures := Samples.figures

end Glaze.Falls.Main
