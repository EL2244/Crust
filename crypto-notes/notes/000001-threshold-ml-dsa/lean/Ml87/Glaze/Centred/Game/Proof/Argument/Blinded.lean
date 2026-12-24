import Ml87.Glaze.Centred.Game.Proof.Argument.Columns
import Ml87.Glaze.Centred.Game.Proof.Argument.Blind
import Ml87.Glaze.Centred.Game.Proof.Argument.Hides
-- A copy of `Glaze.Centred.Game.Proof.Argument.Blinded` at the constants of ML-DSA-87.
/-! # Zero knowledge of one block and of a whole run -/
namespace Glaze.Game.Argument

theorem blind : Blind := blind_of columns
theorem hides : Hides := hides_of blind

end Glaze.Game.Argument
