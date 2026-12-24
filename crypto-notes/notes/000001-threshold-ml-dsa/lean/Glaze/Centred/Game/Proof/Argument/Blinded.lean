import Glaze.Centred.Game.Proof.Argument.Columns
import Glaze.Centred.Game.Proof.Argument.Blind
import Glaze.Centred.Game.Proof.Argument.Hides
-- A copy of `Glaze.Game.Proof.Argument.Blinded` for lists of rows, files and three widths.
/-! # Zero knowledge of one block and of a whole run -/
namespace Glaze.Game.Argument

theorem blind : Blind := blind_of columns
theorem hides : Hides := hides_of blind

end Glaze.Game.Argument
