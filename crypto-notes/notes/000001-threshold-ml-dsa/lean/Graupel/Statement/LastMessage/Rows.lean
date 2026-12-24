import Graupel.Statement.LastMessage.SignBox
import Graupel.Statement.Reductions.Rows
/-! # Graupel: the reductions to the two problems on the table, with a last step that reads no list -/
noncomputable section
namespace Graupel.LastMessage
open Classical Finset Function Common
open Graupel.Proof.Two
/-- The reduction `Graupel.toOpening` with `Blind.tabled` in place of `tabled`. It builds the same rows from one call
to the problem. -/
def toOpening := Sign.Blind.tabled caps engine (R := fun _ : Unit => openingRows.R × openingRows.R) fun k => do
  let x ← sample rowsSk.secret
  let rows ← sample (rowsSk.samples true x (payloadSk x k.s k.γ))
  let y ← call ()
  pure (seedOf x, rows, arrangeOk y.1 + payloadOkMoved k.D, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
/-- The reduction `Graupel.toCircular` with `Blind.tabled` in place of `tabled`. It builds the same rows from one call
to the problem. -/
def toCircular := Sign.Blind.tabled caps engine (R := fun _ : Unit => circularRows.R × circularRows.R) fun k => do
  let v ← sample seedRest
  let y ← call ()
  let rows ← sample (unif (rowsOk.R × rowsOk.R))
  pure (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.γ), rows)
end Graupel.LastMessage
