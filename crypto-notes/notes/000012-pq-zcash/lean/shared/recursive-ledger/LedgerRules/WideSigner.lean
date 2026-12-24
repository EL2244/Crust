import LedgerRules.DialInvariance
import LedgerRules.NamedAssignment
import LedgerRules.SigWordsAddress
/-! The dial sc = 3: the wide signer under the closed test. -/
namespace CompiledCircuits.Cfg
open LedgerRules.ChainCircuits
variable {c : Cfg}
/-- the variables computed from the device's signature g pass G -/
theorem named_w (e : c.sc = 3) {m sd g} (h : WordSigSet.signOf realC c.Sb m sd = some g) : let k := WordSigSet.keyOf realC c.Sb sd
    c.G.Met realC (k.l ++ m.l) ((WordSigSet.varsOf c.Sb realC k m g).getD · 0) := by
  have o := WordSigSet.signOf_ok (WordSigSet.std_ok _).1 h
  simp only [G, e]; exact WordSigSet.verify_met _ (show 65 ≤ 77 ∧ 77 ≤ 80 by decide) o.1 o.2
/-- what the ledger theorems call a decoded signature is one that the plain verifier accepts -/
theorem ver_w (e : c.sc = 3) {σ y} (h : c.Ver σ y) : WordSigSet.verify realC c.Sb (encW y.1) (encW y.2) (WordSigSet.sigOf c.Sb realC σ) = true := by
  have := h.2; simpa only [e, Nat.reduceEqDiff, ite_true, ite_false] using this
/-- stdFour with the wide signer: V, S and the chain id are stdFour's -/
def stdFourW : Cfg := { stdFour with sc := 3 }
theorem stdFourW_P : stdFourW.P = Par.stdFour ∧ stdFourW.Hs = stdFour.Hs ∧ stdFourW.Au = quorum 2 4 ∧ stdFourW.H = stdFour.H ∧ stdFourW.G = WordSigSet.stm stdFourW.Sb ∧ stdFourW.ok = true := ⟨rfl, rfl, rfl, rfl, rfl, by decide⟩
#guard (read "C=4,dQuad=13,m=8,ts=1,K=16384,r=2,d=4,sc=3,two=0,lag=512").map (fun c => (c.circ, c.branch)) = some (stdFourW.circ, stdFourW.branch)
/-- the set id is not the chain id word, so no first block of the signer is a tag block of the ledger -/
theorem id_ne_chid : stdFourW.Sb.id ≠ encW stdFourW.chid := by decide +kernel
#print axioms id_ne_chid
#print axioms named_w
#print axioms ver_w
#print axioms stdFourW_P
end CompiledCircuits.Cfg
