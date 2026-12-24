import Graupel.Adaptive.Whole.Statement.Signer
import Graupel.Statement.Reductions.Rows
/-! # Graupel under adaptive corruption: the named solvers below the ideal signer

Each term is the advantage of a named layer around a caller B of the ideal signer. The rows of the two solvers on the
table are those of the static reductions toOpening and toCircular. The five solvers of the lock's problem are those of
Statement.Centre, and the two forgers are the static ones. -/
noncomputable section
namespace Graupel.Falls.Signer
open Classical Finset Function Common Graupel.Adaptive Graupel.Proof
variable (rel : Bool)

/-- The solver of ring-LWE under the opening key. It builds the rows of Graupel.toOpening from one call to the problem. -/
def toOpening := tabled caps engine rel (R := fun _ : Unit => openingRows.R × openingRows.R) fun k => do
  let x ← sample rowsSk.secret
  let rows ← sample (rowsSk.samples true x (payloadSk x k.s k.γ))
  let y ← call ()
  pure (seedOf x, rows, arrangeOk y.1 + payloadOkMoved k.D, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
/-- The solver of circular security. It builds the rows of Graupel.toCircular from one call to the problem. -/
def toCircular := tabled caps engine rel (R := fun _ : Unit => circularRows.R × circularRows.R) fun k => do
  let v ← sample seedRest
  let y ← call ()
  let rows ← sample (unif (rowsOk.R × rowsOk.R))
  pure (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.γ), rows)
/-- The static forger that fits the count: Graupel.toForger at the opening, and at a release the forger that rejects some
attempts in advance. -/
def toForger := if rel then LastMessage.toForger caps engine else Graupel.toForger caps engine
/-- A caller of the ideal signer. -/
abbrev Caller := Public engine → Prog (Call Top Batch) (Reply caps engine) Output
variable (B : Caller)
/-- The caller once the table is uniform. -/
def tableless := (toCore caps engine).run B
/-- The caller once the blocks are fresh. -/
def freshBlocks := (toInner caps).run (tableless B)
/-- The advantage against ring-LWE under the opening key. -/
def advOpening : ℝ := advantage openingLwe ((toOpening rel).run B ())
/-- The advantage against circular security. -/
def advCircular : ℝ := advantage circular ((toCircular rel).run B ())
/-- The advantage against the generator. -/
def advGenerator : ℝ := advantage generator ((toBlocks caps engine rel).run (tableless B) ())
/-- The sum of the five advantages against the lock's module-LWE, one for each lock secret. -/
def advLock : ℝ := ∑ m, advantage lockLwe ((Centre.reduction (Sign.setup caps engine) m).run
  ((toLock caps engine rel).run (freshBlocks B)) ())
/-- The sum of the terms on the lattice problems of the evaluation and the lock. -/
def machinery : ℝ := advOpening rel B + advCircular rel B + advGenerator rel B + advLock rel B
/-- Key-only forgery against the stock verifier of ML-DSA-65, under a stock key on ideal draws, of which the forger sees
all of t. -/
def advForgery : ℝ := World.rom.nma65 true ((toForger rel).run ((late caps engine).run (freshBlocks B)))
end Graupel.Falls.Signer
