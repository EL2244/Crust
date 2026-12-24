import Rime.Turns.Proof.Covers.Table
import Rime.Turns.Proof.Late.Light
import Rime.Turns.Proof.Late.Top
import Rime.Turns.Proof.Plain.Top
import Rime.Turns.Witness.Proof
/-! # Rime in turns: the theorems -/
namespace Rime.Turns.Main
/-- Theorem 1 and Corollary 1 on Rime's own keys, with numbers. -/
theorem numbers : Numbers ∧ Figures := ⟨numbers_of (classical_of delayed direct lights), figures⟩
/-- The exact bounds, and the counts of the reductions. -/
theorem bounds : ClassicalBound ∧ QuantumBound ∧ Solvers :=
  ⟨classical_of delayed direct lights, quantum_of delayed direct lights, solvers_of lights⟩
theorem purposes : Purposes := Turns.purposes
theorem covers : Covers.Reads ∧ Covers.Teams ∧ Covers.Table ∧ Covers.Short := ⟨Covers.reads, Covers.teams_hold, Covers.table, Covers.short⟩
theorem witnesses : Witness.Claims := Witness.claims
end Rime.Turns.Main
