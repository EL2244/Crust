import Gyre.Async.Statement.Game.Values
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Setup L)
def scal (x : Wire → V L) : Wire → Fin 3584 → Fq := fun w c => p.sc (x w c)
def lifted (l : List Fq) : List (V L) := l.map (algebraMap Fq (V L))

end Gyre.Async.Base
