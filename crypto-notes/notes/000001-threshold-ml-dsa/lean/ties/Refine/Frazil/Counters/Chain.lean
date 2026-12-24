import Refine.Frazil.Proof.Commit.Chains
/-! # The chain of the noise is found under the cap of the search

The search for the longest chain stops at 19 weights. At each number of honest members, all profile widths stay well below the squares of
19 weights, which is why no larger cap yields a different chain. -/
noncomputable section
namespace Refine.Frazil.Counters
open Refine.Frazil.Proof

/-- The chain, with the search capped at m weights. -/
def chainUnder (m n : ℕ) : ℕ × ℕ :=
  let i := Nat.findGreatest (squares · < n) m
  (i, sInf {w | n ≤ squares i + w ^ 2})
/-- Up to the squares of 19 weights, each larger cap gives the same chain. -/
theorem chainTo_same {n : ℕ} (h : n ≤ squares 19) (k : ℕ) : chainTo n = chainUnder (19 + k) n := by
  have e : Nat.findGreatest (squares · < n) (19 + k) = Nat.findGreatest (squares · < n) 19 := by
    induction k with
    | zero => rfl
    | succ k ih => exact (Nat.findGreatest_of_not (P := (squares · < n)) (n := 19 + k) (not_lt.2 (h.trans (squares_mono (by omega))))).trans ih
  simp only [chainTo, chainUnder, e]
theorem ceilDiv_small {a : ℕ} (b : ℕ) (h : a ≤ squares 19) : ceilDiv a b ≤ squares 19 := by
  rcases b with _ | b
  · simp [ceilDiv]
  · exact (ceilDiv_le (by omega)).2 (h.trans (Nat.le_mul_of_pos_left _ (by omega)))
theorem spread_small (p : frazil.profile.Profile) (a : ℕ) : spreadOf p a ≤ squares 19 := by
  obtain ⟨-, b0, -, b1⟩ := spread_bounds p
  have s : 17424 * 3 * squares 12 ≤ squares 19 ∧ 17424 * 1 * squares 11 ≤ squares 19 := by decide +kernel
  by_cases e : a = 0
  · subst e
    exact b0.trans (le_trans (Nat.mul_le_mul_right _ (by split <;> omega)) s.1)
  · rw [show spreadOf p a = spreadOf p 1 by simp only [spreadOf, e, if_false, one_ne_zero]]
    exact b1.trans s.2
/-- **Chains.** The chains of `frazil` are the same under each larger cap. -/
theorem noiseChain_same (p : frazil.profile.Profile) (a k : ℕ) :
    noiseChain p a = chainUnder (19 + k) (ceilDiv (spreadOf p a) (17424 * (panelSize p a - p.cheaters.val))) :=
  chainTo_same (ceilDiv_small _ (spread_small p a)) k
end Refine.Frazil.Counters
