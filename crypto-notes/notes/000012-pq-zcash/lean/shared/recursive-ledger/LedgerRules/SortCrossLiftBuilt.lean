import LedgerRules.SortGridBuiltSlot
import LedgerRules.SortCrossLift
/-! xlift2 on the built slot hQuad, orders with ends. -/
namespace LedgerRules.QuadSorting
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.TallyMatch
theorem xlift2 {P two d m R} (h : P.QuadOk two false d m R) [Flo P (hQuad P two false d m R)] (em mde G dc a C) : let g := dialOf P two R
    Cores P two d m R em (All · mde · (IndexedForms.leakY g dc) a C) C (inTwo G dc g C) := by
  intro g
  have an := @Bool.and_eq_true_iff
  have k := honest em h mde a C (.inl rfl) (B := inTwo G dc g C) (fun x b => (an.1 (an.1 b).1).1) (two_hk G dc (C := C))
  have e : atY dc g C C = IndexedForms.leakY g dc C := if_pos rfl
  exact ⟨k.1.leak e, k.2.1.leak e, k.2.2.leak e⟩
end LedgerRules.QuadSorting
#print axioms LedgerRules.QuadSorting.xlift2
