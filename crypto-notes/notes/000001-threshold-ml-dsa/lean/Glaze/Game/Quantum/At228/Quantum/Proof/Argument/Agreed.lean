import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Top
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Calm
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Makes
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Opens
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Owns
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Sounds
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Solid
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Four
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Slow
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Shifted
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tallied
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Timely
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Taped
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Parted
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Traced
import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Priced
import Glaze.Game.Proof.Argument.Lifts
import Glaze.Game.Quantum.Databases.Main
/-! # The board rarely differs -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (lifts)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum.Databases
export Glaze.Game.Quantum.Databases (Rarely rarely)
end Glaze.Game.At228.Quantum.Databases
namespace Glaze.Game.At228.Quantum.Argument
open Agree

theorem agreed_of (h : Databases.Rarely) : Agreed :=
  agreed_of_parts shifted (tallied_of opens) timely taped four
    (priced_of h (tallied_of opens) parted slow traced (calm_of At228.Argument.lifts makes_ok opens (sounds_of solid) owns))
theorem agreed : Agreed := agreed_of Databases.rarely

end Glaze.Game.At228.Quantum.Argument
