import Ml87.Glaze.Groups.Proof.Fixed.FurtherData
/-! # The bound on the further group 9 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem further9 : under further[9] = true := by decide +kernel

end Glaze.Game.Joined.Fix
