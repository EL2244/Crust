import Gyre.Async.Proof.Runs.RunAttemptTop
import Gyre.Async.Proof.Runs.RunAttemptTrue
import Gyre.Async.Proof.Signing.SignsAttemptDef
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.JoinRun
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}

theorem readsTo_le (k : ℕ) : readsTo k ≤ k := by unfold readsTo; split_ifs <;> omega
theorem valsAt_chain : ∀ n, ∀ j < n, valsAt (chainPre c s D n) (.pre j) = preVal c s D j
  | 0, _, h => absurd h (by omega)
  | n + 1, j, h => by
    rw [chainPre_succ, valsAt, List.lookup_append, lookup_chain]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [if_pos ⟨j, h, rfl⟩, valsAt_chain n j h]; rfl
    · rw [if_neg (by rintro ⟨i, hi, e⟩; cases e; omega)]; simp
theorem eq_chain {n : ℕ} {vals : List (Step × List A)} (e : vals.map (·.1) = (List.range n).map Step.pre)
    (h : ∀ i < n, ∀ xs, (Step.pre i, xs) ∈ vals → xs = preVal c s D i) : vals = chainPre c s D n := by
  rw [chainPre_eq]
  refine List.ext_getElem (by simpa using congrArg List.length e) fun i h5 h6 => ?_
  have hi : i < n := by simpa using h6
  have e1 : (vals[i]).1 = .pre i := by
    have := congrArg (·[i]?) e
    simp only [List.getElem?_map, List.getElem?_range hi, List.getElem?_eq_getElem h5] at this
    exact Option.some.inj this
  simp only [List.getElem_map, List.getElem_range]
  exact Prod.ext e1 (h i hi _ (e1 ▸ List.getElem_mem h5))

end Gyre.Async.JoinRun
