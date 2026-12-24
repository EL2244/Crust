import Gyre.Band.Engine.Strong.Proof.Quantum
/-! # The strong form of the engine with wide masks: the theorems -/
namespace Gyre.Engine.BandStrong

theorem realizes : Realizes := realizes_of thetaExists step_parts_twin stepRelease stepOther
theorem unforgeable : Unforgeable := unforgeable_of realizes
theorem asks : Asks := fun _ H E 𝒜 g N L pk =>
  Band.asksOnce' _ L N _ (Band.Released.reduces' H E N _ (starts H E g N 𝒜)).2 pk
theorem byRule : ByRule := byRule'
theorem againstQuantum : AgainstQuantum := againstQuantum'
theorem staysQuantum : StaysQuantum := staysQuantum'
theorem quantumToStock : QuantumToStock := quantumToStock'
end Gyre.Engine.BandStrong
