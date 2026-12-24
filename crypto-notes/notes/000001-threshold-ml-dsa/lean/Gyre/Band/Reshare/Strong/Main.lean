import Gyre.Band.Reshare.Strong.Proof.Quantum
/-! # The strong form with resharing and wide masks: the theorems -/
namespace Gyre.Reshare.BandStrong

theorem realizes : Realizes := realizes'
theorem unforgeable : Unforgeable := unforgeable'
theorem asks : Asks := fun _ H E 𝒜 g N L pk =>
  Band.asksOnce' _ L N _ (Band.Released.reduces' H E N _ (starts H E g N 𝒜)).2 pk
theorem againstQuantum : AgainstQuantum := againstQuantum'
theorem staysQuantum : StaysQuantum := staysQuantum'
theorem quantumToStock : QuantumToStock := quantumToStock'
end Gyre.Reshare.BandStrong
