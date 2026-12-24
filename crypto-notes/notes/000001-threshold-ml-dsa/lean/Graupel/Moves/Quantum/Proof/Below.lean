import Graupel.Moves.Quantum.Proof.CountAll
import Graupel.Moves.Quantum.Proof.Fetch
import Graupel.Moves.Quantum.Proof.GateAll
import Graupel.Moves.Quantum.Proof.JoinTop
import Graupel.Moves.Quantum.Proof.PadsHop
import Graupel.Moves.Quantum.Proof.ToolSeals
import Graupel.Moves.Quantum.Proof.TossTop
import Graupel.Moves.Quantum.Proof.WaitsAll
/-! # Across resharing with calls in superposition: all hops below front -/
namespace Graupel.Reshare.Moves.Steady
attribute [local irreducible] Wide.Steady.Calmed Wide.Steady.Gated Wide.Steady.Seals Wide.Steady.Waits Wide.Steady.Tosses
  Wide.Steady.Padding Wide.Steady.Joins Fetches Profiles Imitated Paid
theorem below : Below where
  calmed := Wide.Steady.calmed
  gated := Wide.Steady.gates
  seals := Wide.Steady.seals_le
  waits := Wide.Steady.waits
  tosses := Wide.Steady.tosses
  pads := Wide.Steady.padding
  joins := Wide.Steady.joins
  fetches := Steady.fetches
  profiles := Steady.profiles
  imitated := Steady.imitated
  paid := Steady.paid
end Graupel.Reshare.Moves.Steady
