import Rejected.Basic
open Finset Real
namespace Rejected
namespace Numeric
noncomputable section
open Classical

theorem ceil_div (N D : ℕ) (hD : 0 < D) : (N : ℝ) / D ≤ ((N / D + 1 : ℕ) : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [div_le_iff₀ hD']
  have h : N < (N / D + 1) * D := by
    have h1 := Nat.div_add_mod N D
    have h2 := Nat.mod_lt N hD
    rw [Nat.add_mul, Nat.mul_comm (N / D) D]; omega
  exact_mod_cast h.le

theorem size_le (x : Zq) : size x ≤ 4190208 := by
  have h := ZMod.natAbs_valMinAbs_le x
  have h2 : q / 2 = 4190208 := by rw [q_val]
  unfold size
  rw [← Int.natCast_natAbs]
  rw [h2] at h
  exact_mod_cast h

end

/-- 8380417000000 = 10^6 q, 3141592 < 10^6 π. -/
theorem sin_lower (X : ℕ) (s : ℝ) (hX : 1 ≤ X) (h1 : (X : ℝ) ≤ s) (h2 : s ≤ 4190208) :
    (3141592 * X : ℝ) * (6 * 8380417000000 ^ 2 - (3141592 * X : ℝ) ^ 2) / (6 * 8380417000000 ^ 3)
      ≤ sin (π * s / (q : ℕ)) := by
  have hq : ((q : ℕ) : ℝ) = 8380417 := by rw [q_val]; norm_num
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  rw [hq]
  have hp := pi_gt_d6
  have hθ : (0 : ℝ) < 3141592 * X / 8380417000000 := by positivity
  have a1 := sin_gt_sub_cube hθ
  have a2 : sin (3141592 * X / 8380417000000) ≤ sin (π * s / 8380417) := by
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith [pi_pos]
    · rw [div_le_iff₀ (by norm_num)]; nlinarith [pi_pos]
    · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      have : (3.141592 : ℝ) * X ≤ π * s := by nlinarith
      nlinarith
  have a3 : (3141592 * X : ℝ) * (6 * 8380417000000 ^ 2 - (3141592 * X : ℝ) ^ 2) / (6 * 8380417000000 ^ 3)
      = 3141592 * X / 8380417000000 - (3141592 * X / 8380417000000) ^ 3 / 6 := by
    field_simp
  linarith

end Numeric
end Rejected
