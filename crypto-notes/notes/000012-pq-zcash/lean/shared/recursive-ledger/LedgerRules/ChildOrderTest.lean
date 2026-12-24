import LedgerRules.VerifierSideTests
/-! The test of the order condition: steps 0-6 carry the port, 7..n the tops of tree 0; below step n nothing is squeezed, ground, asked or shown, but the half of step 6. -/
def CompiledCircuits.MaskedVerifierText.firstOk (t : Text) (n : Nat) : Bool := decide (6 < n ∧ n < t.sp.length ∧ (t.sp.map (·.cm)).getD n 0 = n - 6) && (t.sp.take n).zipIdx.all fun s => s.1.cm = 0 ∧ s.1.sq = [] ∧ s.1.ix.isEmpty ∧ s.1.g = 0 ∧ (s.1.hi ↔ s.2 = 6)
