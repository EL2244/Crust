import LedgerRules.SpreadCheck
import LedgerRules.EndStatementsRows
import LedgerRules.CompletenessEnd
import LedgerRules.SpreadEvidence
/-! The checked file gives RS, and RS fills it. -/
namespace CompiledCircuits
open TowerField LedgerRules.ChainCircuits TowerProofs.SliceQuantum
variable {I : Inst} {P : Par} {Hs : Hist} {G : Stm} {r d : Nat} {ex : ByteArray} {n id : Nat} {p : Prog} {L : Lay}
theorem sS_nat : (sRS P r d).Natural := relOf_nat P fun h i => ⟨SS_hom h P r d 1 i.1 i.2, itemS_hom h i.1, SIn.ports_hom h P (spreadBare_nat P.C r d 1) i⟩
theorem sS_ok {gs y w} (k : (sRS P r d).checkG I.cv G ex n p L gs = true) (t : OnTab (table (parse ex) n) (parse ex).NB id y w) :
    let i := Tr.sin.ofVars (.blank P (spreadAu P.C r d)) (wit L decW w)
    itemS (val I.o) i.1 = decW y ∧ ∃ l, RS I.o P Hs r d 1 (.s i.1) (.s i.2) = some l ∧ Signed G (sigs gs w) l :=
  have ⟨_, a, b⟩ := signed sS_nat k t; have c := Bool.and_eq_true_iff.1 (List.all_append.symm.trans ((live_ok P).1 a.1))
  ⟨a.2.1, _, RS_s.2 ⟨(R_s P _).trans (ite_eq_left (Bool.and_eq_true_iff.2 ⟨(SIn.shape_iff P _ _).2 (Tr.sin.unit_ofVars _ _), c.1⟩)), c.2⟩, b _ a.2.2 _⟩
theorem sS_fills {gs a} (k : (sRS P r d).full I.cv G ex n p gs a = true) {x u l} (e : RS I.o P Hs r d 1 (.s x) (.s u) = some l) (on : P.off .sSig = false)
    (g : Sigs G gs l) (id X) : ∃ w, Fills ex n id (encW (itemS (val I.o) x)) X w := by
  obtain ⟨e, m⟩ := RS_s.1 e
  rw [R_s, on] at e; split at e; swap; cases e
  have c := Bool.and_eq_true_iff.1 ‹_›
  cases e; exact relOf_fills sS_nat k (x, u) ((SIn.shape_iff P _ _).1 c.1) (List.all_append.trans (Bool.and_eq_true_iff.2 ⟨c.2, m⟩)) g id X
#print axioms sS_ok
#print axioms sS_fills
end CompiledCircuits
