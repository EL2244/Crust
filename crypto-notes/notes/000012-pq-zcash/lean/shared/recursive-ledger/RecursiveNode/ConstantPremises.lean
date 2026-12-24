import RecursiveNode.LeafObjects
/-! The parts of Wd that are theorems: the constants; one event for all files over the history child. -/
set_option autoImplicit false
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.HiddenFolds CompiledCircuits.MaskedVerifierText LedgerRules.ChainCircuits.CachedHistory LedgerRules.RecursiveRows
def Eb (c : Cfg) (k : ℕ) : W4 := let o := opsB c.nt c.chid; if k = 9 then o.H 1043 [zero o] else Nat.repeat (fun x => o.H 1026 [x, x]) k (zero o)
theorem empQuad (c : Cfg) (h) : ∀ k ≤ 8, CachedHistory.cw (val (c.IQ h).x.o) c.Eb k = emp (c.IQ h).x.o k := fun k l => by
  have a : ∀ k, emp (c.IQ h).x.o k = Nat.repeat (fun x => (opsB c.nt c.chid).H 1026 [x, x]) k (zero (opsB c.nt c.chid)) := fun k => by
    induction k with
    | zero => rfl
    | succ k ih => rw [emp, ih, Nat.repeat]; simp [CachedHistory.hc, ca, Inst.x, instQ, opsQuadK, DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.record, DomainTagNumber.ka, DomainTagNumber.fin]
  rw [a, show _ = c.Eb k from (ite_eq_right (by omega)).symm, CachedHistory.cw]; generalize c.Eb k = w
  exact ((c.IQ h).real.num (encW w)).trans ((c.IQ h).real.de w)
/-- the premise fit is met by one branch on c's own dials -/
example (c : Cfg) (a : c.age = 0) (R r) : c.P = upP c.P (Dial.par ⟨c.P, 13, 8, R, r, none⟩) := by simp only [upP, Dial.par, P, vt, a]; rfl
end CompiledCircuits.Cfg
#print axioms CompiledCircuits.Cfg.empQuad
