import Common.Hops.Proof.Basic
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Signer.Whole.Game
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
attribute [local irreducible] least moved first
variable {c : Ora → Bool}

theorem calls_hash (y : Bytes) : Law.Calls c (hash y) 1 := Hop.calls_one _

end Moulin.Proof.Up
