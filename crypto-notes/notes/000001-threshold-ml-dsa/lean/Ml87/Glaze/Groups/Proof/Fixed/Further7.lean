import Ml87.Glaze.Groups.Proof.Fixed.FurtherData
/-! # The bound on the further group 7 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem further7 : under further[7] = true := by decide +kernel

end Glaze.Game.Joined.Fix
