import Ml87.Glaze.Groups.Proof.Fixed.FurtherData
/-! # The bound on the further group 1 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem further1 : under further[1] = true := by decide +kernel

end Glaze.Game.Joined.Fix
