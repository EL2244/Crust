import Graupel.Adaptive.Statement
import Common.Tools.GaussConv
noncomputable section
namespace Graupel.Adaptive
open Classical Real Finset Function Common Common.Gauss
open scoped ENNReal
variable {N : ℕ} (p : Fin N → PMF ℤ)

/-- The distribution of the sum over H. -/
def total (H : Finset (Fin N)) : PMF ℤ := (each N p).map fun y => ∑ i ∈ H, y i
def weight (H : Finset (Fin N)) (R : ℤ) (i : Fin N) (x : ℤ) : ℝ≥0∞ := p i x * total p (H.erase i) (R - x)
/-- The distribution of the draw of party i, given that the draws of H sum to R. -/
def post (H : Finset (Fin N)) (R : ℤ) (i : Fin N) : PMF ℤ :=
  if h : tsum (weight p H R i) ≠ 0 ∧ tsum (weight p H R i) ≠ ⊤ then .normalize _ h.1 h.2 else .pure 0

theorem total_apply (H : Finset (Fin N)) (R : ℤ) : total p H R = mean (each N p) fun y => ind (∑ i ∈ H, y i = R) := by
  rw [← mean_ind_eq, total, mean_map]

theorem sum_update {H : Finset (Fin N)} {i : Fin N} (hi : i ∈ H) (y : Fin N → ℤ) (x R : ℤ) :
    ∑ j ∈ H, update y i x j = R ↔ ∑ j ∈ H.erase i, y j = R - x := by
  rw [sum_update_of_mem hi, sdiff_singleton_eq_erase]; constructor <;> intro h <;> linarith

theorem tsum_weight {H : Finset (Fin N)} {i : Fin N} (hi : i ∈ H) (R : ℤ) : tsum (weight p H R i) = total p H R := by
  rw [total_apply, mean_each_update p i]
  refine tsum_congr fun x => ?_
  simp only [weight, total_apply, sum_update hi]

theorem total_mul_post {H : Finset (Fin N)} {i : Fin N} (hi : i ∈ H) (R x : ℤ) :
    total p H R * post p H R i x = weight p H R i x := by
  have e := tsum_weight p hi R
  unfold post
  split_ifs with h
  · rw [PMF.normalize_apply, ← e, mul_comm, mul_assoc, ENNReal.inv_mul_cancel h.1 h.2, mul_one]
  · have z : tsum (weight p H R i) = 0 := by
      by_contra z
      exact h ⟨z, e ▸ PMF.apply_ne_top _ _⟩
    rw [← e, z, zero_mul, ENNReal.tsum_eq_zero.1 z x]

theorem shows_update (y : Fin N → ℤ) (nx : Shown N → Option (Fin N)) (i : Fin N) (x : ℤ) :
    ∀ (k : ℕ) (H : Finset (Fin N)) (v : Shown N), i ∉ H → shows (update y i x) nx k H v = shows y nx k H v
  | 0, _, _, _ => rfl
  | k + 1, H, v, h => by
    simp only [shows]
    cases nx v with
    | none => rfl
    | some j =>
      by_cases g : j ∈ H ∧ 2 ≤ #H
      · simp only [if_pos g]
        rw [update_of_ne (by rintro rfl; exact h g.1), shows_update y nx i x k _ _ fun m => h (mem_of_mem_erase m)]
      · simp only [if_neg g]

theorem bayes (nx : Shown N → Option (Fin N)) (g : Shown N → ℝ≥0∞) : ∀ (k : ℕ) (H : Finset (Fin N)) (R : ℤ) (v : Shown N),
    mean (each N p) (fun y => ind (∑ i ∈ H, y i = R) * g (shows y nx k H v)) =
      total p H R * mean (falls (post p) nx k H R v) g
  | 0, H, R, v => by simp only [shows, falls, mean_pure, mean_mul_const, total_apply]
  | k + 1, H, R, v => by
    simp only [shows, falls]
    cases nx v with
    | none => simp only [mean_pure, mean_mul_const, total_apply]
    | some i =>
      by_cases h : i ∈ H ∧ 2 ≤ #H
      swap
      · simp only [if_neg h, mean_pure, mean_mul_const, total_apply]
      simp only [if_pos h, mean_bind]
      rw [mean_each_update p i]
      simp only [sum_update h.1, update_self, shows_update _ nx i _ k _ _ (notMem_erase i H), bayes nx g k]
      rw [mean, mean, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [← mul_assoc, ← mul_assoc, total_mul_post p h.1, weight]

theorem real_eq (σ : ℝ) (c : Fin N → ℝ) (H : Finset (Fin N)) (next : Strategy N) (k : ℕ) :
    real σ c H next k = (total (fun i => gauss σ (c i)) H).bind fun R =>
      (falls (post fun i => gauss σ (c i)) (next R) k H R []).map (R, ·) := by
  refine ext_mean fun g => ?_
  simp only [real, mean_map, mean_bind]
  have e (y : Fin N → ℤ) : g (∑ i ∈ H, y i, shows y (next (∑ i ∈ H, y i)) k H []) =
      ∑' R : ℤ, ind (∑ i ∈ H, y i = R) * g (R, shows y (next R) k H []) := by
    rw [tsum_eq_single (∑ i ∈ H, y i) fun R hR => by rw [ind_neg (Ne.symm hR), zero_mul], ind_pos rfl, one_mul]
  simp only [e]
  rw [mean, mean]
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun R => bayes _ (next R) (fun v => g (R, v)) k H R []

theorem total_empty : total p ∅ = .pure 0 := ext_mean fun g => by simp [total]

theorem total_erase {H : Finset (Fin N)} {i : Fin N} (hi : i ∈ H) : total p H = conv (total p (H.erase i)) (p i) := by
  ext R
  rw [conv_apply, ← tsum_weight p hi]
  exact tsum_congr fun x => mul_comm _ _

end Graupel.Adaptive
