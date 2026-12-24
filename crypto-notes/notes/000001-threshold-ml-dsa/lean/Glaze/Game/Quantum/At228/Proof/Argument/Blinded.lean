import Glaze.Game.Quantum.At228.Proof.Argument.Columns
import Glaze.Game.Quantum.At228.Proof.Argument.Blind
import Glaze.Game.Quantum.At228.Proof.Argument.Hides
/-! # Zero knowledge of one block and of a whole run -/
namespace Glaze.Game.At228.Argument

theorem blind : Blind := blind_of columns
theorem hides : Hides := hides_of blind

end Glaze.Game.At228.Argument
