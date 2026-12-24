import Ml87.Glaze.Centred.Witness.Lasting
import Ml87.Glaze.Centred.Witness.Void
-- A copy of `Glaze.Centred.Reach.Main` at the constants of ML-DSA-87.
/-! # How far the claims under a generated key reach: primitives that meet the premises of the controls, and the count of calls that voids the bound -/
namespace Ml87.Glaze.Centred

theorem Runs.lastingMet : _root_.Glaze.Game.Generated.LastingMet := _root_.Glaze.Game.Generated.lastingMet
theorem Keys.voidPast : _root_.Glaze.Game.Generated.VoidPast := _root_.Glaze.Game.Generated.voidPast

end Ml87.Glaze.Centred
