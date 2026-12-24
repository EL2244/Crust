import Gyre.Async.Quantum.Proof.Hashed.DoomGroundOne
import Gyre.Async.Quantum.Proof.Hashed.DoomHeld
import Gyre.Async.Quantum.Proof.Hashed.DoomLater
import Gyre.Async.Quantum.Proof.Hashed.DoomRare
import Gyre.Async.Quantum.Proof.Hashed.DoomTop
open Common
namespace Gyre.Async.Hashed
open Gyre.Async.Arith
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]
theorem Doom.doomed_from (lifting : Lifting L) (lifts : Lifts L) : Doomed L :=
  have g := Doom.grounded lifting (Doom.singled lifting lifts)
  Doom.doomed_of g Doom.rare (Doom.later g (Doom.held lifting g))
end Gyre.Async.Hashed
