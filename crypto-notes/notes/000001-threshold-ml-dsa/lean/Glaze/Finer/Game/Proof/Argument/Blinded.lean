import Glaze.Finer.Game.Proof.Argument.Columns
import Glaze.Finer.Game.Proof.Argument.Blind
import Glaze.Finer.Game.Proof.Argument.Hides
-- A copy of `Glaze.Game.Proof.Argument.Blinded` for cells of 11 bits and more signers.
/-! # Zero knowledge of one block and of a whole run -/
namespace Glaze.Game.Argument

theorem blind : Blind := blind_of columns
theorem hides : Hides := hides_of blind

end Glaze.Game.Argument
