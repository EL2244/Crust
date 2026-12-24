import Gyre.Async.Statement.Game.Fallback
/-! # The salts that the simulator reads

The simulator takes 0 for the bytes between honest positions. -/
open Common
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Classical
variable {L : Type} [Field L] [Algebra Fq L]
  (ς : SaltName (V L) → ℕ)

/-- The number of bytes that `p` charges for the salt name `x`. It is 0 when `p.pair` holds for the parts of `x`, which is
the case between honest positions. Otherwise it is `ς x`, which is the case for bytes toward corrupt kings. -/
def Setup.open (p : Setup L) (x : SaltName (V L)) : ℕ := if p.pair x.1 x.2.2.1 x.2.2.2 then 0 else ς x

end Gyre.Async.Base
