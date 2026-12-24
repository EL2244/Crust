import LedgerRules.ChildRelation
/-! An executable test of the child's relation, row by row. -/
namespace LedgerRules.ChainCircuits.ChildWeights
open List
def places : List (Nat × Nat × Nat × List Pd × List Pd × List Pd) := (range 16).flatMap fun l => (range 8).flatMap fun q => (range 8).map fun k => (l, q, k, pl 0 l q 0, pl 1 l q k, pl 2 l q k)
def kf (c : Nat) (y : U) : U := if c = 1 then y else if y = 1 then .ofNat c else km (.ofNat c) y
theorem kf_eq (c y) : kf c y = km (.ofNat c) y := by unfold kf; split; subst c; exact (km_1 _).symm; split; subst y; exact (km_c _).symm; rfl
instance {s p q} : Decidable (AddRow s p q) := inferInstanceAs (Decidable (_ = _))
instance {x y D p} : Decidable (Bor x y D p) := inferInstanceAs (Decidable (_ = _))
@[irreducible] def vals (T : Nat → U) : Array UInt32 := nodes.foldl (fun a e => a.push (ByteBridge.ror (a.getD e.2.1 0 ^^^ a.getD e.2.2.1 0) (.ofNat e.2.2.2))) (#[0] ++ (Array.range 352).map (half T))
namespace Tab
variable (L : Tab)
def sumF (i : Nat) (l : List Pd) : U := l.foldr (fun e s => kf e.co (if e.vw = 0 then L.word i e.w e.src &&& bm e.j else bU (tb (L.word i e.w e.src) e.j)) ^^^ s) 0
theorem sumF_eq (i l) : L.sumF i l = L.sum i l := by simp only [sumF, sum, term, kf_eq]
def rowOk (i : Nat) : Bool := let o := (Array.range 16).map (L.out i); let T := L.T i
  let a := vals T; let v := (a.getD · 0)
  places.all (fun (l, q, k, a, b, c) => (if L.sumF i a = 1 then L.sumF i b ^^^ (if q ≤ 4 then lim (o.getD l .z) k else 0) else 0) = L.sumF i c) &&
  (v 0 = 0 && (range 352).all (fun h => v (h + 1) = half T h) && nodes.all (fun e => v e.1 = ByteBridge.ror (v e.2.1 ^^^ v e.2.2.1) (.ofNat e.2.2.2)) && adds.all fun e => AddRow (v e.1) (v e.2.1) (v e.2.2)) &&
  (range 2).all fun s => (range 4).all fun h => Bor (T (244-4*s+h)) (T (240+8*s+h)) (T (408+4*s+h)) (if h = 0 then 0 else T (407+4*s+h))
def chk : Bool := (range L.R).all L.rowOk && L.stSum L.R = L.beW 8
attribute [local irreducible] nodes adds pl
theorem chk_holds (h : L.chk = true) : L.Holds := by
  simp only [chk, rowOk, Bool.and_eq_true, all_eq_true, mem_range, decide_eq_true_eq, sumF_eq] at h
  refine ⟨fun i a l b q c k d => ?_, h.2, fun i a => have z := (h.1 i a).1.2; ⟨((vals (L.T i)).getD · 0), z.1.1.1, z.1.1.2, z.1.2, z.2⟩, fun i a => (h.1 i a).2⟩
  have := (h.1 i a).1.1 (l, q, k, _) (mem_flatMap.2 ⟨l, mem_range.2 b, mem_flatMap.2 ⟨q, mem_range.2 c, mem_map.2 ⟨k, mem_range.2 d, rfl⟩⟩⟩); simpa [Eqn, b] using this
#print axioms chk_holds
end LedgerRules.ChainCircuits.ChildWeights.Tab
