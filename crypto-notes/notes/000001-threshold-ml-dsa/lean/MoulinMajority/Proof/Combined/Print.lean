import MoulinMajority.Model.Bytes.Combined
noncomputable section
namespace MoulinMajority.OnBytes
open _root_.Real
set_option exponentiation.threshold 6000

theorem pow_le_twice {x c θ : ℝ} {k : ℕ} (x0 : 0 ≤ x) (c1 : 1 ≤ c) (hx : x ≤ c / 2 ^ k) (t0 : 0 ≤ θ) (t1 : θ ≤ 1)
    (hk : k - 1 ≤ k * θ) : x ^ θ ≤ 2 * c / 2 ^ k := by
  have a : (2 : ℝ) ^ k / 2 ≤ (2 ^ k) ^ θ := by
    rw [← rpow_natCast, ← rpow_mul zero_le_two, ← rpow_sub_one two_ne_zero]
    exact rpow_le_rpow_of_exponent_le one_le_two hk
  calc x ^ θ ≤ (c / 2 ^ k) ^ θ := rpow_le_rpow x0 hx t0
    _ = c ^ θ / (2 ^ k) ^ θ := div_rpow (by linarith) (by positivity) θ
    _ ≤ c / (2 ^ k / 2) := by gcongr; exact rpow_le_self_of_one_le c1 t1
    _ = _ := by field_simp
theorem inner_le {Y c c' : ℝ} {i j : ℕ} (y0 : 0 ≤ Y) (c1 : 1 ≤ c) (c2 : 1 ≤ c') (hi : i ≤ 512) (hj : j ≤ 4096)
    (hy : Y + 1 / 2 ^ 4900 ≤ c / 2 ^ i) (h : 1.04 * (2 * c / 2 ^ i) + 1 / 2 ^ 134 ≤ c' / 2 ^ j) :
    (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) ≤ 2 * c' / 2 ^ j := by
  have i' : (i : ℝ) ≤ 512 := by exact_mod_cast hi
  have j' : (j : ℝ) ≤ 4096 := by exact_mod_cast hj
  have a := pow_le_twice (θ := 511 / 512) (by positivity) c1 hy (by norm_num) (by norm_num) (by linarith)
  exact pow_le_twice (by positivity) c2 (le_trans (by gcongr) h) (by norm_num) (by norm_num) (by linarith)
theorem figure_le {q d h R e Y Z a r b T : ℝ} (R0 : 0 ≤ R) (a0 : 0 ≤ a) (r0 : 0 ≤ r) (ha : d * q / 2 ^ 254 ≤ a ^ 2)
    (hb : (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) ≤ b)
    (hr : Z + h / 2 ^ 254 + 1 / 2 ^ 82 + e + 1.001 * R * (1 / 2 ^ 1000 + 1.02 * b) ≤ r ^ 2)
    (hT : (2.001 * a + 1 / 2 ^ 160 + r) ^ 2 ≤ T) : bound q d h R e Y Z ≤ T := by
  have u := (Real.sqrt_le_sqrt ha).trans_eq (Real.sqrt_sq a0)
  have w : √(Z + h / 2 ^ 254 + 1 / 2 ^ 82 + e + 1.001 * R * (1 / 2 ^ 1000 + 1.02 *
      (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ))) ≤ r :=
    (Real.sqrt_le_sqrt (le_trans (by gcongr) hr)).trans_eq (Real.sqrt_sq r0)
  unfold bound
  exact le_trans (by gcongr) hT

theorem one_batch : (33 : ℝ) / 2 ^ (22.88 : ℝ) ≤ 33 / 5000000 := by
  have a : (5000000 : ℝ) ≤ 2 ^ (22.88 : ℝ) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← rpow_natCast ((2 : ℝ) ^ (22.88 : ℝ)), ← rpow_mul zero_le_two]
    calc (5000000 : ℝ) ^ 2 ≤ 2 ^ ((45 : ℕ) : ℝ) := by rw [rpow_natCast]; norm_num
      _ ≤ _ := rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  gcongr
theorem near_root_le {x y : ℝ} {m : ℕ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x ^ m ≤ y ^ (m + 1)) : x ^ ((m : ℝ) / (m + 1 : ℕ)) ≤ y := by
  rw [div_eq_mul_inv, rpow_mul x0, rpow_natCast]
  exact (rpow_le_rpow (by positivity) h (by positivity)).trans_eq (pow_rpow_inv_natCast y0 m.succ_ne_zero)
theorem inner_near {Y a b c e : ℝ} (y0 : 0 ≤ Y) (b0 : 0 ≤ b) (e0 : 0 ≤ e) (ha : Y + 1 / 2 ^ 4900 ≤ a) (hb : a ^ 511 ≤ b ^ 512)
    (hc : 1.04 * b + 1 / 2 ^ 134 ≤ c) (he : c ^ 4095 ≤ e ^ 4096) :
    (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) ≤ e := by
  have a0 : 0 ≤ a := le_trans (by positivity) ha
  have u : a ^ (511 / 512 : ℝ) ≤ b := by simpa using near_root_le (m := 511) a0 b0 hb
  have v : c ^ (4095 / 4096 : ℝ) ≤ e := by simpa using near_root_le (m := 4095) (le_trans (by positivity) hc) e0 he
  refine le_trans (rpow_le_rpow (by positivity) (le_trans ?_ hc) (by norm_num)) v
  have := (rpow_le_rpow (by positivity) ha (by norm_num : (0 : ℝ) ≤ 511 / 512)).trans u
  gcongr
/-- Values at placeholders that grow with the number of queries as classical rates do. -/
theorem printed : bound (2 ^ 180) (2 ^ 32) (2 ^ 180) (2 ^ 23) 0 0 0 ≤ 1 / 2 ^ 39 ∧
    bound (2 ^ 180) (2 ^ 32) (2 ^ 180) (2 ^ 23) 0 (1 / 2 ^ 45) (1 / 2 ^ 12) ≤ 1.01 / 2 ^ 12 ∧
    bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 23) 0 0 0 ≤ 1 / 2 ^ 81 ∧
    bound (2 ^ 128) (2 ^ 32) (2 ^ 128) (2 ^ 23) 0 (1 / 2 ^ 97) (1 / 2 ^ 64) ≤ 1.01 / 2 ^ 64 ∧
    bound (2 ^ 180) (2 ^ 32) (2 ^ 180) (2 ^ 23) (33 / 2 ^ (22.88 : ℝ)) 0 0 ≤ 1 / 2 ^ 17 := by
  have zero := inner_le (Y := 0) (c := 1) (c' := 1.001) (i := 500) (j := 134) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨figure_le (a := 1 / 2 ^ 21) (r := 1 / 2 ^ 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero
      (by norm_num) (by norm_num),
    figure_le (a := 1 / 2 ^ 21) (r := 0.01566) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (inner_le (c := 1.001) (c' := 2.09) (i := 45) (j := 45) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num) (by norm_num),
    figure_le (a := 1 / 2 ^ 47) (r := 1.001 / 2 ^ 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero
      (by norm_num) (by norm_num),
    figure_le (a := 1 / 2 ^ 47) (r := 0.01566 / 2 ^ 26) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (inner_le (c := 1.001) (c' := 2.09) (i := 97) (j := 97) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num) (by norm_num),
    figure_le (a := 1 / 2 ^ 21) (r := 0.0026) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero
      (le_trans (add_le_add_left (add_le_add_right one_batch _) _) (by norm_num)) (by norm_num)⟩
theorem estimated : Values := by
  have zero := inner_le (Y := 0) (c := 1) (c' := 1.001) (i := 500) (j := 134) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have deep := inner_near (Y := 1 / 2 ^ 63) (a := 1.001 / 2 ^ 63) (b := 1.1 / 2 ^ 63) (c := 1.15 / 2 ^ 63) (e := 1.2 / 2 ^ 63) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have flat := inner_near (Y := 1 / 2 ^ 97) (a := 1.001 / 2 ^ 97) (b := 1.15 / 2 ^ 97) (c := 1.2 / 2 ^ 97) (e := 1.25 / 2 ^ 97) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨figure_le (a := 1 / 2 ^ 21) (r := 1 / 2 ^ 36) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero
      (by norm_num) (by norm_num),
    figure_le (a := 1 / 2 ^ 47) (r := 1.001 / 2 ^ 41) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero
      (by norm_num) (by norm_num),
    figure_le (a := 1 / 2 ^ 21) (r := 0.0026) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero
      (le_trans (add_le_add_left (add_le_add_right one_batch _) _) (by norm_num)) (by norm_num),
    figure_le (a := 1 / 2 ^ 47) (r := 1.2 / 2 ^ 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) deep (by norm_num) (by norm_num),
    figure_le (a := 1 / 2 ^ 47) (r := 1.418 / 2 ^ 28) (by norm_num) (by norm_num) (by norm_num) (by norm_num) deep (by norm_num) (by norm_num),
    figure_le (a := 0) (r := 1.135 / 2 ^ 37) (by norm_num) (by norm_num) (by norm_num) (by norm_num) flat (by norm_num) (by norm_num)⟩
end MoulinMajority.OnBytes
