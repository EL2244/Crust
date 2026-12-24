import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Graupel.Proof.UpPadSpec
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Circuit.Base1Graupel
noncomputable section
namespace Graupel.Proof.Up.Ground
open Classical Finset Function
open Graupel.Proof.Sign (Engine Caps)
open Graupel (Streams)
variable
  {i i' : Fin 56}

theorem same_place (e : i.val / 7 = i'.val / 7) (e' : position i = position i') : i = i' := by
  have : i.val % 7 = i'.val % 7 := congrArg Fin.val e'
  ext; omega
end Graupel.Proof.Up.Ground
