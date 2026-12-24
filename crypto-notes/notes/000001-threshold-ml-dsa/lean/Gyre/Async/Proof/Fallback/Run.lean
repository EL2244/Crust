import Gyre.Async.Proof.Signing.Run
import Gyre.Async.Statement.Game.Fallback
open Common
noncomputable section
namespace Gyre.Async.Fallback
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Classical
variable {L : Type} [Field L] [Algebra Fq L]

def blankOf : (x : Call₂ (V L)) → x.Reply | .old x => x.blank | .mul _ => 0 | .salt .. => none

structure Shift (L : Type) where (val : Sid ℕ (V L) → ℕ → ℕ → Val → V L) (vec : Sid ℕ (V L) → Step → ℕ → ℕ → ℕ → V L)
end Gyre.Async.Fallback
