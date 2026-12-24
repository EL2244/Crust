import Ml87.Glaze.Common.Tools.GaussVec
import Ml87.Glaze.Common.Tools.Renyi
-- A copy of `Common.Tools.GaussShift`, cut to what is used here, with no constant changed.
/-! # Gaussians with different centres: Rényi divergence -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common.Gauss
variable {m : ℕ} {β : Type}

/-! ## Rényi divergence -/

/-- The Rényi sum of two Gaussians of one width, exactly. -/
theorem renyi_gauss_eq {s : ℝ} (hs : s ≠ 0) (a u v : ℝ) : renyi a (gauss s u) (gauss s v) =
    .ofReal (exp (a * (a - 1) * (u - v) ^ 2 / (2 * s ^ 2)) * theta s (a * u + (1 - a) * v) /
      (theta s u ^ a * theta s v ^ (1 - a))) := by
  have tu := theta_pos' hs u
  have tv := theta_pos' hs v
  have e : ∀ x : ℤ, gauss s u x ^ a * gauss s v x ^ (1 - a) =
      .ofReal (exp (a * (a - 1) * (u - v) ^ 2 / (2 * s ^ 2)) / (theta s u ^ a * theta s v ^ (1 - a)) *
        rho s (x - (a * u + (1 - a) * v))) := fun x => by
    rw [gauss_apply hs, gauss_apply hs, ENNReal.ofReal_rpow_of_pos (div_pos (rho_pos _ _) tu),
      ENNReal.ofReal_rpow_of_pos (div_pos (rho_pos _ _) tv),
      ← ENNReal.ofReal_mul (rpow_nonneg (div_pos (rho_pos _ _) tu).le _), div_rpow (rho_pos _ _).le tu.le,
      div_rpow (rho_pos _ _).le tv.le, rho, rho, rho, ← exp_mul, ← exp_mul, div_mul_div_comm, div_mul_eq_mul_div (exp _),
      ← exp_add, ← exp_add]
    congr 3; field_simp; ring
  simp only [renyi_eq_sum, e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (by positivity) (rho_pos _ _).le)
    ((summable_rho' hs _).mul_left _), tsum_mul_left, div_mul_eq_mul_div]
  rfl

/-- For real centres, above the smoothing width, it costs the further factor `((1 + δ)/(1 - δ))^a`. -/
theorem renyi_gauss_le {α s a : ℝ} (hα : 1 ≤ α) (hs : α ≤ s) (ha : 1 < a) (u v : ℝ) :
    renyi a (gauss s u) (gauss s v) ≤
      .ofReal (((1 + delta α) / (1 - delta α)) ^ a * exp (a * (a - 1) * (u - v) ^ 2 / (2 * s ^ 2))) := by
  have hs0 : 0 < s := by linarith
  have tu := theta_pos hs0 u
  have tv := theta_pos hs0 v
  rw [renyi_gauss_eq hs0.ne']
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  set w := a * u + (1 - a) * v
  have e : theta s w / (theta s u ^ a * theta s v ^ (1 - a)) = theta s w / theta s u * (theta s v / theta s u) ^ (a - 1) := by
    rw [div_rpow tv.le tu.le, rpow_sub tu, rpow_sub tv, rpow_sub tv, rpow_one, rpow_one]
    have := (rpow_pos_of_pos tu a).ne'
    have := (rpow_pos_of_pos tv a).ne'
    field_simp
  have hK : 0 < (1 + delta α) / (1 - delta α) :=
    div_pos (by linarith [delta_nonneg α]) (by linarith [delta_lt_one hα])
  rw [e, show a = 1 + (a - 1) by ring, rpow_add hK, rpow_one, add_sub_cancel_left]
  exact mul_le_mul (theta_div_le hα hs _ _)
    (rpow_le_rpow (div_pos tv tu).le (theta_div_le hα hs _ _) (by linarith)) (by positivity) hK.le

end Common.Gauss
