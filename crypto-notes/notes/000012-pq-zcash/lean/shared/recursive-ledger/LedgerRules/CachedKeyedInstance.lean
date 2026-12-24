import LedgerRules.CachedDerivations
import LedgerRules.ClosedEndStatements
/-! An instance for bd. It is I but for tag 1044, the service child's keyed step; over instQ it has both free-key calls (relX's premise). The ledger's tags are below 256, where it equals I. -/
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
def Inst.x (I : Inst) : Inst where
  o := { I.o with H := fun t xs => if t = 1044 then decW (cmpC realC 40 27 (encW (xs.getD 0 .z)) (encW (xs.getD 1 .z)) ⟨(encW (xs.getD 2 .z)).a, 0, 0, 0⟩) else I.o.H t xs }
  cv t := if t = 1044 then Z else I.cv t
  num := I.num
  real := ⟨I.real.de, I.real.ed, fun t xs s u => by
    have n : t ≠ 1044 := fun e => by simp [std, e] at u
    simp only [std, n, ite_false] at u ⊢; exact I.real.H t xs s u, I.real.M, I.real.num, I.real.lt⟩
theorem x_other (I : Inst) {t} (n : t ≠ 1044) (xs) : I.x.o.H t xs = I.o.H t xs := ite_eq_right n
theorem freeQuad (c : Cfg) (h pk Kp) : Free (c.instQ h pk Kp).x.o realC := have r := (c.instQ h pk Kp).real
  ⟨fun k j => by
    have e : (c.instQ h pk Kp).x.o.H 68 [decW k, decW j] = finB (decW k) (decW j).a := by simp [Inst.x, Cfg.instQ, opsQuadK, DomainTagNumber.leaf, DomainTagNumber.quad, DomainTagNumber.record, DomainTagNumber.ka, DomainTagNumber.fin]
    rw [e, finB, ← r.de (ByteBridge.cmp ..), ByteBridge.cmp_eq, r.ed]; generalize realC = f; rfl,
   fun k g w => by simp only [Inst.x, ite_true, List.getD_cons_zero, List.getD_cons_succ, r.ed]⟩
#print axioms freeQuad
end CompiledCircuits
