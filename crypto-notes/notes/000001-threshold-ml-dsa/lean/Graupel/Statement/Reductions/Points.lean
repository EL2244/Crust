import Graupel.Statement.Reductions.CoinPieces
import Graupel.Statement.Reductions.Held
import Graupel.Statement.Reductions.Pads
import Graupel.Statement.Reductions.Tasks
/-! # Graupel's reductions: names for the game on single attempts

The file brings the types of lists, pads and tasks into the namespaces of the next files. -/
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Listed Totals Seeds Ls PadName Pads Field Stem Pick position joined signed)
end Graupel.Proof.Two.Up
namespace Graupel.Proof.Two.Whole
export Graupel.Proof.Whole (Party)
end Graupel.Proof.Two.Whole
noncomputable section
namespace Graupel.Proof.Two.Whole
open Classical Finset Function Common Graupel.Proof.Two.Up
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Two.Up.Held (Values)
variable {E : Engine} {S : Setup E}

/-- The public data of a task. -/
abbrev Task := Proof.Whole.Task
/-- A share of the opening key with forty values, as resharing deals them. Used in the proof alone. -/
abbrev Point (S : Setup E) := S.Share × Values
end Graupel.Proof.Two.Whole
