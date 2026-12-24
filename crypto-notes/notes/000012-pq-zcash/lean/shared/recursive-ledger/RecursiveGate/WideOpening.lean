import RecursiveVerifier.EvaluatorTables
import RecursiveVerifier.CarryBlockRows
import LedgerRules.SpanWideAsNarrow
/-! Opening for a wide id: the step's rows give the reading that Rows asks; nar = rdW xb ct. Any shape, file, cap. -/
namespace RecursiveGate
open TowerField RecursiveVerifier RecursiveVerifier.ProductDecider LedgerRules.BackendDecider LedgerRules.BackendDecider.CarryBlocks CompiledCircuits RowChecker
theorem glue_of {s : Shp} {kl b x v} (o : cOk b s.zb s.nb = true) (r : RowsW s kl (Gm b) x v) : (glueC b).Sat v := by
  have all : ∀ y, fmul (lcv v (Gm b 0 y)) (lcv v (Gm b 1 y)) = lcv v (Gm b 2 y) ∧ lcv v (Gm b 3 y) = T.zero ∧ dotv v ((List.range 8).map fun i => (Gm b (16 + i) y, Gm b (24 + i) y)) = lcv v (Gm b 8 y) := fun y => by
    by_cases l : y < 2 ^ (s.nb + 2); exact r.2.2 y l
    simp only [(hG o).2.1 _ y (not_lt.1 l), lcv]
    exact ⟨iF_inj (by rw [iF_mul, iF_zero, mul_zero]), trivial, iF_inj (by simp [iF_dotv, lcv, iF_zero])⟩
  simp only [glueC, Glue.Sat, List.forall_mem_map]
  exact ⟨fun y _ => (all y).1, fun y _ => (all y).2.1, fun y _ => (all y).2.2⟩
attribute [local irreducible] wideEq wideOk kwOk cOk tableC kl ko in
theorem open_wide {s : Shp} {k b x v xb ct cap} (e : wideEq k = true) (z : kwOk k = true) (o : cOk b s.zb s.nb = true) (t : wideOk xb ct b cap = true) (l : cap + s.zb ≤ 2 ^ s.nb)
    (r : RowsW s (RecursiveVerifier.kw k) (Gm b) x v) (one : x.getD 0 0 = 1#64) : let w := rdW xb ct v
    (w 168 = 1#64 ∧ (∀ j < cap, Leaf.BK Leaf.RealLg (blk w j)) ∧ ∀ q ∈ tableC b, (WideChildrenModel.ren xb q).Holds w) ∧ ∀ j < 8, w (168 + j) = x.getD j 0 :=
  ⟨wide_read e t ((r.1 0 (by omega)).trans one) (fun j a g u => by
    have := r.2.1 j (by omega) g u; rwa [kw_all z (by omega) u, kw_all z (by omega) u, kw_all z (by omega) u] at this) (glue_of o r), fun j a => (rdW_same (by omega)).trans (r.1 j a)⟩
#print axioms open_wide
end RecursiveGate
