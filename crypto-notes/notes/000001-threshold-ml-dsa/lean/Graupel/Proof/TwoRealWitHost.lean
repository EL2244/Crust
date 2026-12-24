import Graupel.Proof.TwoRowsCycle
import Graupel.Proof.TwoSignCoreEarly
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.UpPadSpec
import Graupel.Statement.Reductions.Caller
import Graupel.Statement.Reductions.Imitate
noncomputable section
namespace Graupel.Proof.Two.Actual.Wit
open Classical Finset Function Real Common
open Graupel.Proof.Games
open Graupel.Proof.Sign (Top)
open Graupel.Proof.Up (Keys)
open Graupel (Within)
open Graupel.Proof.Up.Held (added)
open Graupel.Proof.Two.Up.Held (error)
open Graupel (RQ)
set_option maxRecDepth 100000

theorem locks_zero {e : rowsOk.R} (h : e.2.2.2 = 0) (r) : ∑ i, Rows.locks e r i ^ 2 ≤ 42200 ^ 2 := by
  rw [Rows.locks, h, Pi.zero_apply, ← Rows.cut8_zero, Rows.gadget_held.2.2.2.1 0 fun _ =>
    show 2 * |(0 : ℤ)| < _ by decide +kernel]; simp

end Graupel.Proof.Two.Actual.Wit
