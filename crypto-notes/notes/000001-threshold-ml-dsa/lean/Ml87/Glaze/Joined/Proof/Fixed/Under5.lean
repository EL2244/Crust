import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 5 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under5 : under groups[5] = true := by decide +kernel

end Glaze.Game.Joined.Fix
