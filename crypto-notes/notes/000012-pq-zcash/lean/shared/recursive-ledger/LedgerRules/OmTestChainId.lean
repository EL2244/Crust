import LedgerRules.OmPolynomialTest
import LedgerRules.OmTestChainIdLemmas
theorem CompiledCircuits.OmPolyForm.omOk_chainId (a b c d) : omOk (HiddenChild.pinned [a, b, c, d]) = omOk (HiddenChild.pinned [0, 0, 0, 0]) := by rw [omOk, OP, OmTransport.omG_congr (OmTransport.pos_eq a b c d), ← OP, ← omOk]
#print axioms CompiledCircuits.OmPolyForm.omOk_chainId
