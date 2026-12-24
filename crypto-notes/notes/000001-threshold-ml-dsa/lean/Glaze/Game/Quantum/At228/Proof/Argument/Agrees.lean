import Glaze.Game.Quantum.At228.Proof.Argument.Mirrors
import Glaze.Game.Quantum.At228.Proof.Argument.Counted
import Glaze.Game.Quantum.At228.Proof.Argument.Rare
import Glaze.Game.Quantum.At228.Proof.Argument.Steps
import Glaze.Game.Quantum.At228.Proof.Argument.Sound
import Glaze.Game.Quantum.At228.Proof.Argument.Pools
import Glaze.Game.Quantum.At228.Proof.Argument.Steady
/-! # The board rarely differs, and the top of a tree is rarely met -/
namespace Glaze.Game.At228.Argument

theorem agrees_of (_ : Coset) (hD : DegreeTest) (hM : Mixes) (hP : Points) (hL : Places) (hF : Lifts) : Agrees :=
  agrees_of_parts mirrors counted (rare_of hD hM hP hL)
    (steady_of hF steps reads_ok stays looks (sound_of hD hL hP hF) owns (pools_of steps reads_ok) (opens_of steps reads_ok))

end Glaze.Game.At228.Argument
