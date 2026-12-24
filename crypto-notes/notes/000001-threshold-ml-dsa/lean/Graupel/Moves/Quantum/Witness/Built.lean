import Graupel.Moves.Quantum.Witness.ShownSpec
/-! # The seed of the toy KEM whose capsule is its key -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control
open Common

/-- **The toy KEM draws its key pair from a uniform seed**, so the controls on it speak of some seed. -/
theorem showing_seeded : Nonempty (Seeded showing) := ⟨{ Sd := Unit, gen := fun _ => ((), ()), law := (PMF.map_const _ _).symm }⟩
end Graupel.Reshare.Moves.Steady.Control
