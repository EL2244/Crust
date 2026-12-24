import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 10 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under10 : under groups[10] = true := by decide +kernel

end Glaze.Game.Joined.Fix
