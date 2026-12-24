import Sylvanite.Spec.Lemmas.Math.Sampler.Positions
import Sylvanite.Proof.Math.Sampler.Uniform
/-! Bounds on the probability that sampling the `l` query positions fails. -/
open PMF ENNReal
namespace Sylvanite.Sampler

theorem fresh_none {logN v} (hb : logN ≤ 64) (h : Asc logN v) :
    (fresh logN v).dist none = ((v.length : ℝ≥0∞) / 2 ^ logN) ^ 256 := by
  rw [fresh_eq, tries_none, once_fresh_none hb h]; rfl

theorem positionsFrom_none_le {logN} (hb : logN ≤ 64) (l) {v} (h : Asc logN v) :
    (positionsFrom logN l v).dist none ≤ l * (((v.length + l : ℕ) : ℝ≥0∞) / 2 ^ logN) ^ 256 := by
  induction l generalizing v with
  | zero => simp [positionsFrom]
  | succ l ih =>
    rw [dist_positionsFrom_succ]
    refine (bind_none_le _ _ (l * (((v.length + (l + 1) : ℕ) : ℝ≥0∞) / 2 ^ logN) ^ 256)
      fun c hc => ?_).trans ?_
    · rw [fresh_some hb h] at hc
      have hc : c ∉ v ∧ c < 2 ^ logN := by by_contra g; exact hc (if_neg g)
      have := ih (h.insert hc.1 hc.2)
      rwa [List.orderedInsert_length, Nat.add_assoc, Nat.add_comm 1] at this
    · rw [fresh_none hb h, Nat.cast_add l, Nat.cast_one, add_mul, one_mul, add_comm]
      gcongr
      omega

theorem positions_none_le {logN} (hb : logN ≤ 64) (l : ℕ) :
    (positions logN l).dist none ≤ l * ((l : ℝ≥0∞) / 2 ^ logN) ^ 256 := by
  simpa [positions] using positionsFrom_none_le hb l (v := []) ⟨.nil, by simp⟩

example : Asc 3 [1, 4, 7] := ⟨by decide, by decide⟩

end Sylvanite.Sampler
