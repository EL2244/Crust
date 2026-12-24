import LedgerRules.LiveLaw
/-! The pair duty of the history slot, and the rows that one LOCK takes; both windows. -/
namespace LedgerRules.ChainCircuits
open PrunedWindows
variable {W : Type} [DecidableEq W] (o : Ops W) {P : Par} (two : Bool) (hP : P.Ok) {K : Nat}
/-- no two accepted actions have one index and one pair -/
def PairOnce (P : Par) (Hs : Hist) : Prop := ∀ {vs s}, Run o P Hs vs s → (acts vs).Nodup
include hP in
theorem hGap_pair (hl : two = true → P.lag = 0) : PairOnce o P (hGap P two K) := fun r => by
  have i := run_inv o two hP r
  unfold List.Nodup; rw [← hfrom_acts 0, List.pairwise_map]
  refine i.apart.imp_of_mem fun {a b} ma _ q e => ?_
  rcases fit_idx two hP (i.fit a ma) with f | f
  · exact q.2 (a.2.1, a.2.2.1) (e ▸ .head _) (by simp [pick, f])
  · exact q.2 (a.2.1 + 1, a.2.2.2) (e ▸ .tail _ (.head _)) (by simp [pick, ← f])
/-- a LOCK of life age takes at most age / 2 rows (with two) or age - 1 (without): 8 or 15 at age 16 -/
theorem lock_rows {n x age : Nat} (h : x < n + age) : (reads two n x).length ≤ if two then age / 2 else age - 1 := by
  rw [length_reads]; cases two <;> simp <;> (try split) <;> omega
#print axioms hGap_pair
end LedgerRules.ChainCircuits
