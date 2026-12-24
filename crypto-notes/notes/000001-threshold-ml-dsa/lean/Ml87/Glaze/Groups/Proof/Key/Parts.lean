import Ml87.Glaze.Groups.Proof.Key.Sums
import Ml87.Glaze.Groups.Statement.Parts
/-! # Rounded parts with a given sum -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common Common.Gauss Real Finset

theorem density_eq {v : ℝ} (h : 0 ≤ v) (y : ℝ) : density v y = phi1 √v y := by rw [density, phi1, rho, sq_sqrt h, sqrt_mul (by positivity), mul_comm √v]
theorem parts : Parts := fun t ht x r s => by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  refine ⟨?_, fun k hk => ?_⟩
  · have := total_fin n (fun i => x i - r i) s
    simp only [total, ind, ite_mul, one_mul, zero_mul, sum_sub_distrib, ← sub_add, sub_add_eq_add_sub] at this
    simp only [density_eq (show (0 : ℝ) ≤ 8 by norm_num), density_eq (show (0 : ℝ) ≤ 8 * (n + 1 : ℕ) by positivity), Nat.add_sub_cancel]
    push_cast
    convert this
  · simp only [hk, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (by positivity), add_sub_add_left_eq_sub]

end Glaze.Game.Joined.Groups
