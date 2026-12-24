import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 9 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under9 : under groups[9] = true := by decide +kernel

end Glaze.Game.Joined.Fix
