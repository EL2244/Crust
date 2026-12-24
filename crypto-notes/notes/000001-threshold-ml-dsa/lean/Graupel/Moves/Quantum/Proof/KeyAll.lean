import Graupel.Moves.Quantum.Proof.KeyEarly
import Graupel.Moves.Quantum.Proof.KeyFalse
import Graupel.Moves.Quantum.Proof.KeyFree
import Graupel.Moves.Quantum.Proof.KeyLink
import Graupel.Moves.Quantum.Proof.KeyStored
import Graupel.Moves.Quantum.Proof.KeyTop
import Graupel.Moves.Quantum.Proof.KeyTrue
/-! # The four steps on keys -/
namespace Graupel.Reshare.Moves
open Moves.Named in
theorem Steady.steps : Steady.Steps := steps_of falses frees trues ⟨exists_one, exists_two, Link.named, Stored.stored⟩
end Graupel.Reshare.Moves
