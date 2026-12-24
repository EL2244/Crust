import Ml87.Glaze.Groups.Proof.Fixed.FurtherData
/-! # The bound on the further group 6 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem further6 : under further[6] = true := by decide +kernel

end Glaze.Game.Joined.Fix
