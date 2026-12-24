import HashSignerSecurity.Blake3Game
import LedgerRules.WideSigner
/-! The join with the ledger's word 'forged': a decoded signature under a device's key, on a message that the device never signed, is a win at BLAKE3's point. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits HashSigs QuantumVerifier
theorem forged_wins {c : Cfg} (e : c.sc = 3) {σ y} (h : c.Ver σ y) {U : Type} {sd : U → Leaf.Dg} {u} (k : encW y.1 = WordSigSet.keyOf realC c.Sb (sd u)) {θ Q}
    (a : ¬ asked θ (.corrupt u)) (b : ¬ asked θ (.sign u (encW y.2))) (d : Set.ncard {m | asked θ (Q1.sign u m)} ≤ Q u) :
    (b3 realC c.Sb sd).Wins realC c.Sb Q (u, encW y.2, WordSigSet.sigOf c.Sb realC σ) θ :=
  have : _root_.Fact (QuantumVerifier.Fit c.Sb) := ⟨fit_std ..⟩
  have t := b3_text (c := realC) (S := c.Sb) sd u (encW y.2) (WordSigSet.sigOf c.Sb realC σ) (encW y.1)
  ⟨by rw [t.1, ← k, t.2.2]; exact ver_w e h, a, b, d⟩
#print axioms forged_wins
end CompiledCircuits.Cfg
