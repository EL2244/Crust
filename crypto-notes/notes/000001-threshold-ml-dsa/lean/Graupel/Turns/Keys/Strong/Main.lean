import Graupel.Turns.Keys.Strong.Proof.Plain.All
import Graupel.Turns.Keys.Strong.Proof.Tokens.All
import Graupel.Turns.Keys.Strong.Proof.Zero.Costs
import Graupel.Turns.Keys.Strong.Proof.Zero.Join
/-! # The top theorems on the strong and one-more forms, after a tampered dealer or the ideal key generation

The statements are in Graupel/Turns/Keys/Strong/Statement. -/
namespace Graupel.Turns.Keys
open Strong
theorem strong_relays : Plain.Relays := Plain.relays
theorem strong : Plain.Unforgeable := Plain.unforgeable
theorem quantum_strong : Plain.QuantumUnforgeable := Plain.quantum_of Plain.hops lowHops Plain.relays
theorem strong_costs : Plain.Costs := Plain.costs_of Plain.playing
theorem strong_solvers_lifted : Plain.Lifted := Plain.lifted_of Plain.playing
theorem strong_zero_from_graupel : Zero.FromGraupel := Zero.fromGraupel
theorem strong_zero_relays : Zero.Relays := Zero.relays
theorem strong_zero : Zero.Unforgeable := Zero.unforgeable_of strong
theorem strong_zero_costs : Zero.Costs := Zero.costs
theorem strong_tokens : Tokens.Unforgeable := Tokens.unforgeable_of Tokens.hops lowHops Tokens.tallies WithTokens.approvals
theorem quantum_strong_tokens : Tokens.QuantumUnlessBarred := Tokens.quantum_of Tokens.hops lowHops Tokens.tallies
theorem strong_token_costs : Tokens.Costs := Tokens.costs_of Tokens.playing
theorem strong_token_solvers_lifted : Tokens.Lifted := Tokens.lifted_of Tokens.playing
end Graupel.Turns.Keys
