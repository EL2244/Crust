import Glaze.Game.Proof.Argument.Columns
import Glaze.Game.Proof.Argument.Blind
import Glaze.Game.Proof.Argument.Hides
/-! # Zero knowledge of one block and of a whole run -/
namespace Glaze.Game.Argument

theorem blind : Blind := blind_of columns
theorem hides : Hides := hides_of blind

end Glaze.Game.Argument
