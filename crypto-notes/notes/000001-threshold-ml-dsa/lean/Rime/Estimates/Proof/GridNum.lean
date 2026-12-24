import Rime.Estimates.Statement.Grid
open Common.Gauss
noncomputable section
namespace Rime.Estimates.Grid
open Real
variable {n m vp1 vp2 : ℕ} {l : List (ℕ × ℕ)}

def up (x : ℚ) : ℚ := 1 / 2 ^ ⌊min (2847 / 100 * x - 1002 / 1000) 100⌋₊
def lossUp (i vp : ℕ) (U : Fin n → ℕ) : ℚ := ((terms i vp U).map fun p => p.1 * up p.2).sum
def fine (m vp1 vp2 : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  (terms 1 vp1 (block1 l) ++ terms 4 vp2 (block2 l)).all (1 / 2 ≤ ·.2) &&
    decide (1280 * lossUp 1 vp1 (block1 l) + 1536 * lossUp 4 vp2 (block2 l) ≤ 1 / (m + 1))

theorem delta_le_up {x : ℚ} (hx : 1 / 2 ≤ x) : delta √x ≤ up x := by
  have hx' : (1 / 2 : ℝ) ≤ x := by have := (Rat.cast_le (K := ℝ)).2 hx; push_cast at this; exact this
  have hk : (⌊min (2847 / 100 * x - 1002 / 1000) 100⌋₊ : ℚ) ≤ 2847 / 100 * x - 1002 / 1000 :=
    (Nat.floor_le (le_min (by linarith) (by norm_num))).trans (min_le_left _ _)
  rw [up]
  generalize ⌊min (2847 / 100 * x - 1002 / 1000) 100⌋₊ = k at hk
  have hk' : (k : ℝ) ≤ 2847 / 100 * x - 1002 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hk; push_cast at this; exact this
  have h1 := pi_sq_gt
  have h2 := log_two_lt_d9
  have h3 := log_two_gt_d9
  have h := delta_le_rpow (s := √x) (k := k) (sqrt_pos.2 (by linarith)) (by rw [sq_sqrt (by linarith)]; nlinarith)
    (by rw [sq_sqrt (by linarith)]; nlinarith)
  rw [rpow_neg (by norm_num), rpow_natCast] at h
  push_cast
  rwa [one_div]
theorem loss_le {i vp : ℕ} {U : Fin n → ℕ} (h : ∀ p ∈ terms i vp U, 1 / 2 ≤ p.2) : loss i vp U ≤ lossUp i vp U := by
  rw [loss, lossUp, Rat.cast_list_sum, List.map_map]
  refine List.sum_le_sum fun p hp => ?_
  rw [Function.comp_apply, Rat.cast_mul, Rat.cast_natCast]
  exact mul_le_mul_of_nonneg_left (delta_le_up (h p hp)) (Nat.cast_nonneg _)
theorem Sound.factor_nonneg (h : Sound vp1 vp2 l) : 0 ≤ factor vp1 vp2 l := inv_nonneg.2 (sub_nonneg.2 h.2.le)
theorem of_fine (hm : 0 < m) (h : fine m vp1 vp2 l) : Sound vp1 vp2 l ∧ factor vp1 vp2 l ≤ 1 + 1 / m := by
  simp only [fine, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have h1 := loss_le fun p hp => h.1 p (List.mem_append_left _ hp)
  have h2 := loss_le fun p hp => h.1 p (List.mem_append_right _ hp)
  have h3 : (1280 * lossUp 1 vp1 (block1 l) + 1536 * lossUp 4 vp2 (block2 l) : ℝ) ≤ 1 / (m + 1) := by
    have := (Rat.cast_le (K := ℝ)).2 h.2; push_cast at this; exact this
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : total vp1 vp2 l ≤ 1 / (m + 1) := by rw [total]; linarith
  have e : (1 : ℝ) - 1 / (m + 1) = (1 + 1 / m : ℝ)⁻¹ := by field_simp; ring
  have p : 0 < (1 + 1 / m : ℝ)⁻¹ := by positivity
  refine ⟨⟨fun p hp => lt_of_lt_of_le (by norm_num) (h.1 p hp), by linarith⟩, ?_⟩
  rw [factor, inv_le_comm₀ (by linarith) (by positivity)]
  linarith
end Rime.Estimates.Grid
