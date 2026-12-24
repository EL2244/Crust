import Ml87.Glaze.Groups.Statement.Hidden
import Ml87.Glaze.Groups.Statement.Vectors
/-! # The figures on the classes -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Finset Real Common.Gauss

theorem vectors : Vectors := by unfold Vectors; decide +kernel
theorem budgets : Budgets := by unfold Budgets; decide +kernel
theorem delta_two : delta 2 ≤ 1.072 * 2⁻¹ ^ 113 := delta_two_le.trans (by
  rw [show (-(112.9 : ℝ)) = -(113 : ℕ) + 0.1 by norm_num, rpow_add two_pos, rpow_neg two_pos.le, rpow_natCast, inv_pow, mul_comm]
  refine mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) ?_) (by positivity)
  rw [← rpow_natCast, ← rpow_mul two_pos.le]; norm_num)
theorem iota_mem : 0 ≤ iota ∧ iota ≤ 2.15 * 2⁻¹ ^ 113 := by
  have a := delta_two; have b := delta_nonneg 2
  have c : 0 < 1 - delta 2 := by linarith [show (1.072 * 2⁻¹ ^ 113 : ℝ) < 1 by norm_num]
  refine ⟨log_nonneg ((one_le_div c).2 (by linarith)), (log_le_sub_one_of_pos (by positivity)).trans ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ c]
  nlinarith [show (2⁻¹ ^ 113 : ℝ) ≤ 1 / 1000 by norm_num, show (0 : ℝ) < 2⁻¹ ^ 113 by positivity]
theorem classes : Classes := fun L h => by
  obtain ⟨a, b, c, d, e, f⟩ := (by unfold Row.Balanced; decide +kernel : ∀ L ∈ lines,
    (1 ≤ L.T ∧ L.T ≤ L.N ∧ L.N ≤ 25 ∧ 2 ≤ L.h ∧ L.h ≤ min 5 L.m ∧ L.m ≤ 9) ∧
    (∀ w ∈ [L.width.1, L.width.2], 0 < w ∧ (∀ z ∈ Icc 1 L.m, 4 < L.steps z w) ∧ L.spent w 4 ≤ 1) ∧
    (L.Balanced L.T' ∧ L.T ≤ L.T' ∧ L.T' ≤ min L.N (2 * L.T - 1) ∧ L.D ≤ 2520 ∧ 0.7 ≤ L.width.1) ∧
    (∀ z ∈ Icc 1 L.m, 1800 < L.steps z L.width.2 ∧ L.steps z L.width.2 ≤ L.steps z L.width.1) ∧ (18 ≤ L.inner ∧ L.inner ≤ 1758) ∧
    ∀ z ∈ Ioc (min L.h 3) L.m, 2 ^ 24 ∣ L.weight L.T' z 1 ∧ ∀ j ∈ Icc 2 z, L.weight L.T' z j = 0) L h
  refine ⟨⟨a, b⟩, c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2, d, e.1, e.2, f, ?_⟩
  have n : (L.inner + 2 * L.m : ℝ) ≤ 1776 := by exact_mod_cast (by omega : L.inner + 2 * L.m ≤ 1776)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left n (by norm_num)) iota_mem.2 iota_mem.1 (by norm_num)).trans (by norm_num)
theorem keys_class {ρ : Row} (h : ρ ∈ keys) : ρ.Class := by
  obtain ⟨L, hL, rfl⟩ := List.mem_map.1 h; exact (classes L hL).1

end Glaze.Game.Joined.Groups
