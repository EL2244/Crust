import Refine.MoulinMajorityFull.KeyOnly.Statement
import Refine.MoulinMajorityFull.Stock.Proof.Size
/-! # Values of the bound -/
noncomputable section
namespace Refine.MoulinMajorityFull.KeyOnly
open Finset MoulinMajority
set_option exponentiation.threshold 600
theorem floor_le (G : Setup) (q d h Z : ℝ) (adv : ℕ → ℝ) (hh : 0 ≤ h) (hZ : 0 ≤ Z) (ha : ∀ κ, 0 ≤ adv κ ∧ adv κ ≤ 1) :
    1 / 2 ^ 82 + Z + ∑ κ ∈ range G.maxKeys, adv κ ≤ keyOnlyBound G q d h Z adv := by
  unfold keyOnlyBound
  have s : ∑ κ ∈ range G.maxKeys, adv κ ≤ ∑ κ ∈ range G.maxKeys, (1.07 * adv κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) :=
    sum_le_sum fun κ _ => by
      have := Real.self_le_rpow_of_le_one (ha κ).1 (ha κ).2 (by norm_num : (511 / 512 : ℝ) ≤ 1)
      have := Real.rpow_nonneg (ha κ).1 (511 / 512 : ℝ); have : (0 : ℝ) ≤ 1 / 2 ^ 133 := by positivity
      linarith
  have s0 := sum_nonneg fun κ (_ : κ ∈ range G.maxKeys) => (ha κ).1
  generalize ∑ κ ∈ range G.maxKeys, (1.07 * adv κ ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) = y at s ⊢
  have p1 : 0 ≤ h / 2 ^ 254 := by positivity
  have p2 : (0 : ℝ) ≤ 1 / 2 ^ 82 := by positivity
  have x0 : 0 ≤ Z + h / 2 ^ 254 + 1 / 2 ^ 82 + y := by linarith
  calc _ ≤ √(Z + h / 2 ^ 254 + 1 / 2 ^ 82 + y) ^ 2 := by rw [Real.sq_sqrt x0]; linarith
    _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left (by positivity)) 2
theorem floor_caps (G : Setup) (h Z : ℝ) (adv : ℕ → ℝ) : 1 / 2 ^ 40 ≤ keyOnlyBound G (2 ^ 180) (2 ^ 32) h Z adv := by
  unfold keyOnlyBound
  rw [show (2 : ℝ) ^ 32 * 2 ^ 180 / 2 ^ 254 = (1 / 2 ^ 21) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  calc (1 : ℝ) / 2 ^ 40 = (1 / 2 ^ 20) ^ 2 := by norm_num
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (le_add_of_le_of_nonneg (by norm_num) (Real.sqrt_nonneg _)) 2
/-- A row from a bound a^2 on the quantum part, a bound r^2 on the part under the root, and their sum. -/
theorem below_of {Q R i : ℕ} {z a r x : ℝ} (hi : i ≤ 128) (a0 : 0 ≤ a) (r0 : 0 ≤ r) (ha : (Q : ℝ) / 2 ^ 254 ≤ a ^ 2)
    (hr : z + 2 ^ 129 / 2 ^ 254 + 1 / 2 ^ 82 + R * (1.07 * (1.19 * 1.001 / 2 ^ i) + 1 / 2 ^ 133) ≤ r ^ 2)
    (hx : (2.001 * a + 1 / 2 ^ 160 + r) ^ 2 + 1 / 2 ^ 92 ≤ x) : KeyOnlyBelow Q R (1 / 2 ^ i) z x := by
  intro G q d h Z adv hq hh hR hZ b
  have i' : (i : ℝ) ≤ 128 := by exact_mod_cast hi
  have p : (1 : ℝ) / 2 ^ 128 ≤ 1 / 2 ^ i := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two hi)
  have e1 : (1 : ℝ) / 2 ^ 170 ≤ 0.001 * (1 / 2 ^ 128) := by norm_num
  have t (κ) : (adv κ + 1 / 2 ^ 170) ^ (511 / 512 : ℝ) ≤ 1.19 * 1.001 / 2 ^ i :=
    Stock.pow_le_near (by have := (b κ).1; positivity) (by norm_num) (by rw [div_eq_mul_one_div 1.001]; linarith [(b κ).2])
      (by norm_num) (by norm_num) (by linarith)
  have s : ∑ κ ∈ range G.maxKeys, (1.07 * (adv κ + 1 / 2 ^ 170) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133) ≤
      (R : ℝ) * (1.07 * (1.19 * 1.001 / 2 ^ i) + 1 / 2 ^ 133) := by
    refine (sum_le_card_nsmul _ _ (1.07 * (1.19 * 1.001 / 2 ^ i) + 1 / 2 ^ 133) fun κ _ => by linarith [t κ]).trans ?_
    rw [card_range, nsmul_eq_mul]
    have : (G.maxKeys : ℝ) ≤ R := by exact_mod_cast hR
    gcongr
  have u : √(d * q / 2 ^ 254) ≤ a := Real.sqrt_le_iff.2 ⟨a0, le_trans (by gcongr) ha⟩
  have v : √(Z + h / 2 ^ 254 + 1 / 2 ^ 82 + ∑ κ ∈ range G.maxKeys, (1.07 * (adv κ + 1 / 2 ^ 170) ^ (511 / 512 : ℝ) + 1 / 2 ^ 133)) ≤ r :=
    Real.sqrt_le_iff.2 ⟨r0, by
      have : h / 2 ^ 254 ≤ 2 ^ 129 / 2 ^ 254 := by gcongr
      linarith⟩
  refine le_trans ?_ hx
  unfold keyOnlyBound
  gcongr
theorem values : KeyOnlyValues where
  floor := floor_le
  floorAtCaps := floor_caps
  classical := below_of (i := 92) (a := 0) (r := 0.8 / 2 ^ 34) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  classicalOneKey := below_of (i := 92) (a := 0) (r := 1.12 / 2 ^ 41) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  quantum := below_of (i := 56) (a := 1 / 2 ^ 47) (r := 0.8 / 2 ^ 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  quantumOneKey := below_of (i := 56) (a := 1 / 2 ^ 47) (r := 1.003 / 2 ^ 24) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
end Refine.MoulinMajorityFull.KeyOnly
