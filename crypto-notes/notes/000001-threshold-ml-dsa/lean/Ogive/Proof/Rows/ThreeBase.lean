import Ogive.Proof.Rows.Powers
/-! # The factors of Theorem 1 in numbers -/
noncomputable section
set_option exponentiation.threshold 900
namespace Ogive.Ints
open Real Common
open Rime.Constants (ec one_le_ec)

theorem line_of {r} (h : r ∈ Three.rows ++ Three.wider) : ∃ t, (r, t) ∈ lines := by
  rw [← List.map_fst_zip (l₁ := Three.rows ++ Three.wider) (l₂ := tables) (by decide +kernel)] at h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
  exact ⟨x.2, hx⟩
/-- The cost of the stakes, and the room under the printed bits. -/
def Roomy (α Ω lost : ℕ) : Prop := 128 ≤ α ∧ (12221 / 10000 * Ω / (64 * α) : ℚ) ≤ 46 / 100 ∧
  (582 / 100000 + 12221 / 10000 * Ω / (64 * α) : ℚ) ≤ 693147 / 1000000 * (lost / 100 - 204 * (1 / α + 1 / 2 ^ 14 + 1 / 2 ^ 24))
instance (α Ω lost) : Decidable (Roomy α Ω lost) := by unfold Roomy; infer_instance
theorem roomy : ∀ x ∈ lines, x.1.N ≤ 5 → Roomy x.1.α x.2.omega x.1.lost := by decide +kernel
theorem few : ∀ r ∈ Three.rows, r.N ≤ 5 := by decide +kernel
/-- A power of a number below b / 2^n. -/
theorem rpow_scaled {x b z : ℝ} (n : ℕ) (x0 : 0 ≤ x) (b1 : b = 0 ∨ 1 ≤ b) (h : x ≤ b / 2 ^ n) (z0 : 0 ≤ z) (z1 : z < 1) :
    x ^ (1 - z) ≤ b / 2 ^ n * exp (0.6932 * n * z) := by
  rcases b1 with rfl | b1
  · rw [zero_div] at h
    rw [le_antisymm h x0, zero_rpow (by linarith), zero_div, zero_mul]
  refine (rpow_le_rpow x0 h (by linarith)).trans ?_
  rw [rpow_sub (by positivity), rpow_one, div_eq_mul_inv _ (_ ^ z)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [inv_le_comm₀ (by positivity) (exp_pos _), ← exp_neg]
  refine le_trans ?_ (rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right b1 (by positivity)) z0)
  rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two, ← rpow_mul zero_le_two, rpow_def_of_pos two_pos]
  have := log_two_lt_d9
  exact exp_le_exp.2 (by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) z0])
theorem rpow_level {x p : ℝ} (h : 1 / 2 ^ 204 ≤ x) (p1 : p ≤ 1) : x ^ p ≤ exp (log 2 * (204 * (1 - p))) * x := by
  have x0 : 0 < x := lt_of_lt_of_le (by positivity) h
  rw [show p = p - 1 + 1 by ring, rpow_add x0, rpow_one]
  refine mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_nonpos (by positivity) h (by linarith)).trans_eq ?_) x0.le
  rw [one_div, ← rpow_natCast, ← rpow_neg zero_le_two, ← rpow_mul zero_le_two, rpow_def_of_pos two_pos]
  congr 2; push_cast; ring
theorem kit_pow {m : ℕ} (hm : (m : ℝ) ≤ 2 ^ 70) : 0 ≤ ((1 + 2 ^ (-77.9 : ℝ)) * ec ^ 6) ^ m ∧ ((1 + 2 ^ (-77.9 : ℝ)) * ec ^ 6) ^ m ≤ exp 0.00419 := by
  have e1 := one_le_ec
  refine ⟨by positivity, ?_⟩
  have a : (2 : ℝ) ^ (0.1 : ℝ) ≤ 1.0718 := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (by norm_num) (show 10 ≠ 0 by norm_num), ← rpow_natCast, ← rpow_mul (by norm_num)]
    norm_num
  have b : (2 : ℝ) ^ (-77.9 : ℝ) ≤ 1.0718 / 2 ^ 78 := by
    rw [show (-77.9 : ℝ) = 0.1 - (78 : ℕ) by norm_num, rpow_sub two_pos, rpow_natCast]; gcongr
  have c : 1 + (2 : ℝ) ^ (-77.9 : ℝ) ≤ exp (1.0718 / 2 ^ 78) := by linarith [add_one_le_exp (1.0718 / 2 ^ 78 : ℝ)]
  have d : ec ≤ exp (1 / 2 ^ 108) := by linarith [add_one_le_exp (1 / 2 ^ 108 : ℝ), Rime.Num.ec_near]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul c (pow_le_pow_left₀ (by linarith) d 6) (by positivity) (exp_pos _).le) m).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_nat_mul]
  exact exp_le_exp.2 ((mul_le_mul_of_nonneg_right hm (by positivity)).trans (by norm_num))
theorem stake_pow {Ω ω α m c : ℝ} (h0 : 0 ≤ Ω) (h : Ω ≤ ω / 2 ^ 76) (α0 : 0 < α) (m0 : 0 ≤ m) (c0 : 0 < c) (hm : m ≤ 2 ^ 70 / c) :
    (1 + 1.21 * (1.01 * Ω)) ^ (m / α) ≤ exp (12221 / 10000 * ω / (64 * α) / c) := by
  refine (rpow_le_rpow (y := exp (1.2221 * Ω)) (by positivity) (by linarith [add_one_le_exp (1.2221 * Ω)]) (by positivity)).trans ?_
  rw [← exp_mul, exp_le_exp, mul_assoc, ← mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (mul_le_mul h hm m0 (h0.trans h)) α0.le) (by norm_num)).trans_eq ?_
  field_simp; norm_num; ring
theorem exp_le_pow {x y b : ℝ} (h : x ≤ y) (y0 : 0 ≤ y) (y1 : y < 256) (hb : (1 / (1 - y / 256)) ^ 256 ≤ b) : exp x ≤ b := by
  have e : exp x = exp (x / 256) ^ 256 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  exact (pow_le_pow_left₀ (exp_pos _).le (exp_le_inv (y := y / 256) (by linarith) (by positivity) (by linarith)) 256).trans hb
theorem front_ge (Q : ℕ) : 7 * (Q : ℝ) / 2 ^ 256 ≤ Three.frontTerm Q := le_add_of_nonneg_left (by positivity)
theorem power_mem {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 128) : (1 - z) * (1 - 1 / 2 ^ 14) * (1 - 1 / 2 ^ 24) ≤ 1 ∧
    1 - (1 - z) * (1 - 1 / 2 ^ 14) * (1 - 1 / 2 ^ 24) ≤ z + 1 / 2 ^ 14 + 1 / 2 ^ 24 := by constructor <;> nlinarith
theorem exponent_le {w l s P : ℝ} (w0 : 0 ≤ w) (room : 582 / 100000 + w ≤ 693147 / 1000000 * (l - 204 * s)) (h : 1 - P ≤ s) :
    0.000115 + (0.0057001 + w) + log 2 * (204 * (1 - P)) ≤ log 2 * l := by
  have := log_two_gt_d9
  have b : 0 ≤ l - 204 * s := by linarith
  nlinarith [mul_le_mul_of_nonneg_right (show 693147 / 1000000 ≤ log 2 by linarith) b]

theorem top_le {x z w l : ℝ} (hx : 1 / 2 ^ 204 ≤ x) (z0 : 0 < z) (z1 : z ≤ 1 / 128) (w0 : 0 ≤ w)
    (room : 582 / 100000 + w ≤ 693147 / 1000000 * (l - 204 * (z + 1 / 2 ^ 14 + 1 / 2 ^ 24))) :
    exp 0.000115 * (exp (0.0057001 + w) * x ^ ((1 - z) * (1 - 1 / 2 ^ 14) * (1 - 1 / 2 ^ 24))) ≤ 2 ^ l * x := by
  obtain ⟨P1, P0⟩ := power_mem z0 z1
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rpow_level hx P1) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← mul_assoc (exp _) (exp _), ← mul_assoc (_ * exp _), ← exp_add, ← exp_add, rpow_def_of_pos two_pos]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (exponent_le w0 room P0)) (le_trans (by positivity) hx)

/-- The factor of the core before the power of the advantages. -/
def factor (r : Three.Line) (Γ : Setting) : ℝ :=
  ((1 + r.ρ.errors.kit) * ec ^ 6) ^ Γ.Qa * (1 + 1.21 * (1.01 * r.ρ.omega r.α r.cut)) ^ (Γ.Qa / r.α : ℝ)
/-- What the bounds read of a row, where w is the cost of the stakes. -/
structure Read (r : Three.Line) (Γ : Setting) (w : ℝ) : Prop where
  (order : 0 < 1 / (r.α : ℝ) ∧ 1 / (r.α : ℝ) ≤ 1 / 128) (cost : 0 ≤ w ∧ w ≤ 46 / 100)
  room : 582 / 100000 + w ≤ 693147 / 1000000 * (r.lost / 100 - 204 * (1 / r.α + 1 / 2 ^ 14 + 1 / 2 ^ 24))
  factor : 0 ≤ factor r Γ ∧ factor r Γ * exp (1 / 2 ^ 35) ≤ exp (0.0041901 + w) ∧ ((Γ.Qa : ℝ) ≤ 2 ^ 64 → factor r Γ * exp (1 / 2 ^ 35) ≤ exp 0.0114)
  images : 0 ≤ ec ^ (2 * Γ.Qa) ∧ ec ^ (2 * Γ.Qa) ≤ exp (1 / 2 ^ 35)
theorem read (figs : AllFigures) {r} (h : r ∈ Three.rows) {Γ : Setting} (hq : Γ.Qa ≤ 2 ^ 70) : ∃ w, Read r Γ w := by
  obtain ⟨t, ht⟩ := line_of (List.mem_append_left _ h)
  have F := figs _ ht
  obtain ⟨α1, ω1, room⟩ := roomy _ ht (few r h)
  rw [← Rat.cast_le (K := ℝ)] at ω1 room
  push_cast at ω1 room
  dsimp only at F α1 ω1 room
  have q' : (Γ.Qa : ℝ) ≤ 2 ^ 70 := by exact_mod_cast hq
  have q0 : (0 : ℝ) ≤ Γ.Qa := Nat.cast_nonneg _
  have α2 : (128 : ℝ) ≤ r.α := by exact_mod_cast α1
  obtain ⟨d0, d1⟩ := ec_pow (n := 2 * Γ.Qa) (by push_cast; linarith)
  obtain ⟨k0, k1⟩ := kit_pow q'
  have o0 : 0 ≤ r.ρ.omega r.α r.cut := le_trans (by positivity) F.weights.2.le
  have p0 : 0 ≤ (1 + 1.21 * (1.01 * r.ρ.omega r.α r.cut)) ^ (Γ.Qa / r.α : ℝ) := rpow_nonneg (by positivity) _
  have s (c : ℝ) (c0 : 0 < c) (hm : (Γ.Qa : ℝ) ≤ 2 ^ 70 / c) : factor r Γ * exp (1 / 2 ^ 35) ≤
      exp (0.0041901 + 12221 / 10000 * t.omega / (64 * r.α) / c) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul k1 (stake_pow (α := r.α) o0 F.omega (by linarith) q0 c0 hm) p0 (exp_pos _).le) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add]
    exact exp_le_exp.2 (by norm_num; linarith)
  refine ⟨_, ⟨by positivity, one_div_le_one_div_of_le (by norm_num) α2⟩, ⟨by positivity, ω1⟩, room, ⟨mul_nonneg k0 p0, ?_, fun small => ?_⟩,
    by linarith, d1.trans (by linarith [add_one_le_exp (1 / 2 ^ 35 : ℝ)])⟩
  · simpa only [div_one] using s 1 one_pos (by linarith)
  · exact (s 64 (by norm_num) (by linarith)).trans (exp_le_exp.2 (by linarith))
end Ogive.Ints
