import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Messages
/-! # Graupel's reductions: where a pad between honest parties is read

The game on single attempts reads such pads from a random function at the point below and the pair of parties. No
reduction reads them. -/
noncomputable section
namespace Graupel.Proof.Whole.Wide
open Classical Finset Function Common
open Graupel.Proof.Up
open Common (Layer Nothing)
open Graupel.Proof.Sign (Engine Top Caps)

/-- The number of a committee, the name of the run that made the stored keys, and the name of a pad. Used in the proof alone. -/
abbrev Spot := (ℕ × Dig) × PadName

end Graupel.Proof.Whole.Wide
