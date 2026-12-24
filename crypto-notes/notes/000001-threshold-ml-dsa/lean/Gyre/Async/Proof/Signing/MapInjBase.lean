import Gyre.Async.Statement.Game.Calls
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Whole Classical
variable {L : Type} [Field L] [Algebra Fq L]

def offStreams (τ : Place (V L) → V L) : Place (V L) → V L := fun x => match x with
  | .stream .. => 0
  | x => τ x

end Gyre.Async.Base
