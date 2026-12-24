import LedgerRules.SortGrid
import LedgerRules.PairedPackDevice
/-! xlift2: view <= L0 at phi x. Honest runs, closers on the G-grid (G = 16 in the recursive design), any number of stamps of one index, one stamp in a block
    that holds two indices, any expiry. -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Priv.TallyMatch
theorem xlift2 {P two} (d : Dials P two) (R em mde G dc a C) [Lives P two R] : let g := dialOf P two R; Cores P two R em mde (inTwo G dc g C) (IndexedForms.leakY g dc) a C := by
  intro g
  have h : All (design P two R) mde _ _ := two_K G dc d.ok d.vt d.lag d.win R mde C
  have e : atY dc g C C = IndexedForms.leakY g dc C := if_pos rfl
  have r := all_rej d R em mde h
  exact ⟨((all d R mde h).at a C).leak e, (r.1.at a C).leak e, (r.2 a C).leak e⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.xlift2
#print axioms LedgerRules.Priv.TallyMatch.IndexedForms.phi_blank
