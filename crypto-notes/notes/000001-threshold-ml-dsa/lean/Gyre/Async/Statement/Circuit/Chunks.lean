import Gyre.Async.Proof.Runs.Pack
import Gyre.Async.Statement.Circuit.Base
import Gyre.Async.Statement.Circuit.Forms
import Gyre.Async.Statement.Model.Parameters
/-! # Chunks of scalar forms

Helpers that pack scalar forms into the game's forms, 3,584 to a value. -/
open Common

noncomputable section
namespace Gyre.Async.Arith
namespace Forms

/-- The number of values that a call opens. A reveal or a multiply opens `n` values, and any other call opens none. -/
def size {S : Type} : Op S → ℕ
  | .reveal n _ => n
  | .multiply n _ _ _ => n
  | _ => 0

end Forms
end Gyre.Async.Arith

namespace Gyre.Async
namespace Join
open Gyre.Async.Arith Gyre.Async.Arith.Forms

/-- A scalar form on the game's wires, with 3,584 coordinates to a value. -/
abbrev Sv := Sc Wire 3584
abbrev Vw := Av 3584

/-- The key's values s1: the first 1,280 coordinates of chunk 0 of the output's values. -/
def keyS1 : Vec 5 Sv := fun c => Sc.coord (.key 0) (Fin.castLE (by norm_num) c)

end Join
end Gyre.Async
