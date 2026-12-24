import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.IdealGame
/-! # Graupel's reductions: the lock rows of the table

The file reads the coefficients of the 20 lock rows, for one field of the interface `Engine`. -/
open Common
noncomputable section
namespace Graupel.Proof.Two.Rows
open Classical Finset Function
open Graupel (RQ)
open Graupel.Proof.Two.Sign (Engine)

/-- The centred coefficients of lock row `r`, in one half of the rows under ok. They come from `LockRing.centred`, which
inverts the coefficient map by choice. They fill a field of `Engine` that no layer of the claims reads. -/
def locks (x : rowsOk.R) (r : Fin 20) : Vec 60 ℤ := LockRing.centred (x.2.2.2 r)

/-- An interface with the generator's residues and the real rows put in. Used in the proof alone. -/
def fill (E : Proof.Sign.Engine) : Engine :=
  { toEngine := { E with inputs := residues, main := rowsSk, sub := rowsOk, key := seedOf, pay := payloadSk, feed := payloadOkKey }
    plain := payloadOkLock, moved := payloadOkMoved, locks := locks, switch := gswProduct }
end Graupel.Proof.Two.Rows
