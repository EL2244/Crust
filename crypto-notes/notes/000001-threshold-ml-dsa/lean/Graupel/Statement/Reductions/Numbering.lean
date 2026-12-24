import Graupel.Proof.WeightsSpec
import Graupel.Statement.Reductions.Ciphertexts
import Graupel.Statement.Reductions.Commitments
/-! # Graupel's reductions: numbers for digests

The game on stored shares names records, keys and processes by numbers, and the protocol names them by digests. The
reduction across resharing turns digests into numbers by these maps. The claims on signing alone do not read this
file. -/
noncomputable section
namespace Graupel.Proof.Whole
open Classical Finset Function Common Graupel.Proof.Up
open Graupel (Key)
open Common (Layer)
open Graupel.Proof.Sign (Engine Caps)

/-- An injective map from a countable type to the natural numbers, taken by choice. For byte strings, any injective
encoding serves. -/
def number {X : Type} [Countable X] : X → ℕ := (exists_injective_nat X).choose
variable (first : Dig)
/-- The number of a record: 0 for the name `first` of the dealer's sharing, and a positive number of its own for any other
name. -/
def code (name : Dig) : ℕ := if name = first then 0 else number name + 1

end Graupel.Proof.Whole
