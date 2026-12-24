import Graupel.Turns.Keys.Proof.Tokens.Random
/-! # The top theorems on Graupel with tokens and by turns, after a tampered dealer or the ideal key generation

The statements are in Graupel/Turns/Keys/Statement/Tokens. -/
namespace Graupel.Turns.Keys
theorem token_approvals : WithTokens.Approvals := WithTokens.approvals
theorem tokens : WithTokens.Unforgeable := WithTokens.unforgeable_of WithTokens.hops WithTokens.counts token_approvals
theorem tokens_random_functions : WithTokens.Random := WithTokens.random_functions
theorem quantum_tokens : WithTokens.QuantumUnlessBarred := WithTokens.quantum_of WithTokens.hops WithTokens.counts
theorem token_prf_costs : WithTokens.PrfCosts := WithTokens.prfCosts
theorem token_costs : WithTokens.Costs := WithTokens.costs
theorem token_solvers_lifted : WithTokens.Lifted := WithTokens.lifted_of WithTokens.playing
end Graupel.Turns.Keys
