import Glaze.Centred.Witness.Lasting
import Glaze.Centred.Witness.Void
/-! # How far the claims under a generated key reach: primitives that meet the premises of the controls, and the count of calls that voids the bound -/
namespace Glaze.Centred

theorem Runs.lastingMet : _root_.Glaze.Game.Generated.LastingMet := _root_.Glaze.Game.Generated.lastingMet
theorem Keys.voidPast : _root_.Glaze.Game.Generated.VoidPast := _root_.Glaze.Game.Generated.voidPast

end Glaze.Centred
