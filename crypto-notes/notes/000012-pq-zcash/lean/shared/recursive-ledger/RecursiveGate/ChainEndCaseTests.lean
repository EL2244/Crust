import RecursiveGate.CompiledChainTest
/-! Tests that close the remaining cases of the end of rec_chainP on given lists, or lists that hold them; f is advice. -/
namespace RecursiveGate
open CompiledCircuits CompiledCircuits.Cfg CompiledCircuits.FrameRows DerivationTables LedgerRules.ChainCircuits LedgerRules.Safe LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness List
/-- no digest is z; f sends each digest back to its call -/
def ncB (H : ℕ → List W4 → W4) (z : W4) (f : W4 → Option (Call W4)) (D : List (Call W4)) : Bool := D.all fun a => let y := H a.1 a.2; y ≠ z ∧ f y = some a
variable {H z f D}
theorem nc_sp (h : ncB H z f D = true) : ∀ a ∈ D, H a.1 a.2 ≠ z ∧ ∀ b ∈ D, H a.1 a.2 = H b.1 b.2 → a = b := fun a m => have g := fun a m => of_decide_eq_true (all_eq_true.1 h a m)
  ⟨(g a m).1, fun b n e => Option.some.inj ((g a m).2.symm.trans (e ▸ (g b n).2))⟩
variable {E : List (Call W4)} (s : E ⊆ D)
include s
theorem no_find (h : ncB H z f D = true) : find H z E = none := findSome?_eq_none_iff.2 fun a m => by
  rw [if_neg (nc_sp h a (s m)).1, find?_eq_none.2 fun b n e => have e := of_decide_eq_true e; e.1 ((nc_sp h a (s m)).2 b (s n) e.2)]; rfl
theorem no_brk {β G enc Q} (h : ncB H z f D = true) (b : OrBreak (β := β) G enc H z E ([] : List Unit) (fun _ => []) Q) : Q := b.resolve_right fun ⟨J, t, _, _, e, _⟩ => by
  cases subset_nil.1 t; rw [flatMap_nil, append_nil, no_find s h] at e; cases e
theorem no_hit {I : Inst} (h : ncB I.x.o.H (zero I.o) f D = true) : ¬ KeyHit I E := fun ⟨a, m, _, e⟩ => have g := nc_sp h a (s m); e.elim g.1 fun ⟨b, n, x, e⟩ => x (g.2 b (s n) e)
omit s
/-- headers with one digest are equal; no trap word opens -/
def keptB (net : UInt64) (chid : W4) (m : ℕ × (ℕ → TowerField.K)) (l : List O2) : Bool := let Y := (m :: heads2 l).map fun a => (kx fB 0 a.1 a.2 kA, (range a.1).map a.2)
  (Y.all fun a => Y.all fun b => a.1 = b.1 → a.2 = b.2) && l.all fun x => cF 0 (Leaf.n64 (33 + 2 ^ 32 * 27)) (Leaf.d4 (x.1.σ 0) 308) kT ⟨255, 0, 0, 0⟩ ≠ (trap net chid 0, trap net chid 4)
theorem no_lost {net chid m l} (h : keptB net chid m l = true) : ¬ LostP net chid m l := by
  simp only [keptB, Bool.and_eq_true, all_eq_true, forall_mem_map, decide_eq_true_eq, fB_eq, cF_eq] at h
  rintro (⟨a, p, b, q, e, i, u, v, x⟩ | ⟨x, p, e⟩); swap; exact h.2 x p e
  have := congrArg (·[i]?) (h.1 a p b q e); simp only [getElem?_map, getElem?_range u, getElem?_range v] at this; exact x (Option.some.inj this)
/-- the same below each val -/
def keptC [S : Shp] (c : CompiledCircuits.Cfg) (z : Fs) (l : List (ℕ × (ℕ → TowerField.K))) : Bool := l.all fun x => x.1 = 10 → let Y := ((ob c z.b z.d.f false (10, x.2)).σ 1000 :: heads (cach c z l)).map fun a => (kh fB 0 S.hc a kA, (range S.hc).map a)
  (Y.all fun a => Y.all fun b => a.1 = b.1 → a.2 = b.2) && (cach c z l).all fun x => cF 0 (Leaf.n64 (33 + 2 ^ 32 * 27)) (Leaf.d4 (x.σ 0) 308) kT ⟨255, 0, 0, 0⟩ ≠ (trap c.nt c.chid 0, trap c.nt c.chid 4)
theorem no_lostC [S : Shp] {c z l} (h : keptC c z l = true) : ¬ LostC c z l := fun ⟨w, m, y⟩ => by
  have h := of_decide_eq_true (all_eq_true.1 h _ m) rfl
  simp only [Bool.and_eq_true, all_eq_true, forall_mem_map, decide_eq_true_eq, fB_eq, cF_eq] at h
  obtain ⟨a, p, b, q, e, i, u, x⟩ | ⟨x, p, e⟩ := y; swap; exact h.2 x p e
  have := congrArg (·[i]?) (h.1 a p b q e); simp only [getElem?_map, getElem?_range u] at this; exact x (Option.some.inj this)
#print axioms no_lostC
#print axioms no_hit
#print axioms no_brk
#print axioms no_lost
end RecursiveGate
