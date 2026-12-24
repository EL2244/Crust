import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 8 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under8 : under groups[8] = true := by decide +kernel

end Glaze.Game.Joined.Fix
