import Ml87.Glaze.Groups.Proof.Fixed.FurtherData
/-! # The bound on the further group 10 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem further10 : under further[10] = true := by decide +kernel

end Glaze.Game.Joined.Fix
