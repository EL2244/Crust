import Ml87.Glaze.Groups.Proof.Fixed.FurtherData
/-! # The bound on the further group 2 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem further2 : under further[2] = true := by decide +kernel

end Glaze.Game.Joined.Fix
