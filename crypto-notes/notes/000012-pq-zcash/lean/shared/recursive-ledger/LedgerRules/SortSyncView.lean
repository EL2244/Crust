import LedgerRules.ListedWholeRuns
/-! The recursive design's view with the sync service (nodeS; mode-0 asks show their tags), honest runs, every coalition C, the service in it or not:
    both privacy clauses, Count and whole runs at leakL, the design's leak plus the tally's row of lists, while the decoys that C is shown are fresh (their number is counted). -/
namespace LedgerRules.Sort
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.Lists
theorem lists [SvOrd] {P two} (d : Dials P two) (R em mde) [Lives P two R] (adm : List Ev → Bool) (a C) : let g := dialOf P two R
    AllAt (nodeS P (hGap P two R) em) mde (cook em fun x => adm x && inPool g x && listed g C x) (leakL g (UnseenMerges.ListView.epo P two R)) a C :=
  UnseenMerges.ListView.all d.ok d.vt d.lag (dial_ok d.ok d.vt R) (twins_Q R d.ok d.vt d.lag d.win mde) fun x h => by
    simp only [cook, Bool.and_eq_true] at h; exact ⟨h.1.1.2, h.2, h.1.2⟩
end LedgerRules.Sort
#print axioms LedgerRules.Sort.lists
