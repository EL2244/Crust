import Model.AB.Kit
/-! LinkR under a step of one run that calls nothing. -/
namespace E2E.AB
open Lean.Grind MM Fields Classical Skel Skel.Dist E2E.AD E2E.AD.UB E2E.AL
open E2E.PB (PH Tb lz ex ofD IsPass kept lawK hk hidK hidB xOf shiftOf liveOf wsOf psiOf SeedT HasPh Covers passOf vadd)
open AW (QS AS kindOf StS Us Lt funZ)
attribute [local instance] Semiring.natCast Ring.intCast

variable {N : Nat} {E : Env} {k : FKey} {σ σ' : SE} {z : ZF N} {r r' : VS}
theorem Shr.set {m} (a : Shr k σ z m r) (e : r'.1.R = r.1.R ∧ r'.1.cs = r.1.cs ∧ r'.2.O = r.2.O)
    (c : σ'.C = σ.C ∧ σ'.sh = σ.sh ∧ σ'.vq = σ.vq) : Shr k σ' z m r' := by
  obtain ⟨e1, e2, e3⟩ := e; obtain ⟨c1, c2, c3⟩ := c
  exact ⟨e1 ▸ a.kind, e2 ▸ a.cs, e1 ▸ a.fam, by rw [e1, e3]; exact a.O, by rw [e1, c1]; exact a.C, by rw [c1, c2]; exact a.sh,
    by rw [e1, c3]; exact a.key⟩
theorem Bat.set {n b c0 B V} (a : Bat E k σ z n b r c0 B V)
    (e : r'.1.R = r.1.R ∧ r'.1.cs = r.1.cs ∧ r'.2.O = r.2.O ∧ r'.2.W = r.2.W ∧ r'.2.lt = r.2.lt) (c : σ'.par n = σ.par n) :
    Bat E k σ' z n b r' c0 B V := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  exact ⟨e1 ▸ a.kind, e2 ▸ a.cs, a.bat, by rw [c]; exact a.rd, by rw [e1, e5]; exact a.dim, by rw [e1]; exact a.pub,
    by unfold outV; rw [e1, e3, e4]; exact a.out, by rw [e1, e3]; exact a.fit⟩
theorem get_set {l : List VS} {n m : Nat} {x : VS} (e : l[n]? = some r) (h : (l.set n r')[m]? = some x) :
    (m = n ∧ x = r') ∨ (m ≠ n ∧ l[m]? = some x) := by
  by_cases c : n = m
  · subst c; rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at h; cases h; exact .inl ⟨rfl, rfl⟩
  · rw [List.getElem?_set_ne c] at h; exact .inr ⟨fun q => c q.symm, h⟩
end E2E.AB
