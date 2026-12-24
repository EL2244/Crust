import HelpedWhiteout.Statement.Rows
/-! # The bound in numbers -/
noncomputable section
namespace HelpedWhiteout.Rows
open Common Common.Hop
set_option exponentiation.threshold 600

theorem exp_small {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2 ^ 30) : Real.exp x ≤ 1.000001 :=
  (Real.exp_bound_div_one_sub_of_interval h0 (by linarith)).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
theorem samplers {n : ℕ} (h : (n : ℝ) ≤ 2 ^ 64) : (1 + 1 / 2 ^ 77 : ℝ) ^ (n + 1) ≤ 1.0002 := by
  refine (pow_le_pow_left₀ (by positivity) (b := Real.exp (1 / 2 ^ 77)) (by linarith [Real.add_one_le_exp (1 / 2 ^ 77 : ℝ)]) _).trans ?_
  rw [← Real.exp_nat_mul]
  have a : ((n + 1 : ℕ) : ℝ) * (1 / 2 ^ 77) ≤ 0.00013 := by push_cast; linarith
  exact (Real.exp_bound_div_one_sub_of_interval (by positivity) (by linarith)).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
theorem lattice_le {n : ℕ} (h : (n : ℝ) ≤ 2 ^ 64) (sp : Flurry.splitting 8.9 6 ≤ 1.6094) (x : ℝ) {y : ℝ} (y0 : 0 ≤ y) :
    Nonces.terms (1 / 2 ^ 220) 8.9 6 n x y ≤ 1 / 2 ^ 155 + 1.60941 * (|x| + y) := by
  have r1 : Flurry.rounding n ≤ 1.000001 := exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have r0 : 1 ≤ Flurry.rounding n := Real.one_le_exp (by positivity)
  have e1 : Real.exp (n / 2 ^ 97) ≤ 1.000001 := exp_small (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith)
  have s0 : 0 ≤ Flurry.splitting 8.9 6 := (Real.exp_pos _).le
  have a := le_abs_self x
  have a0 := abs_nonneg x
  unfold Nonces.terms
  generalize Flurry.rounding n = r at *
  generalize |x| = z at *
  have b : r * Flurry.splitting 8.9 6 * (x + r * y) ≤ 1.000001 * 1.6094 * (1.000001 * (z + y)) :=
    calc _ ≤ r * Flurry.splitting 8.9 6 * (1.000001 * (z + y)) := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
      _ ≤ _ := by gcongr
  have c : (n : ℝ) * (1 / 2 ^ 220) ≤ 1 / 2 ^ 156 := by linarith
  refine ((mul_le_mul_of_nonneg_left (add_le_add c b) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right e1 (by positivity))).trans ?_
  linarith
theorem figures_of (h : Unforgeable) (r : RowsFit) : Figures := by
  intro N T f m most C pick h1 h2 h3 h4 h5 G w q qS 𝒜 s c hQ hn
  refine (h G _ _ _ _ (r.1 N T f m most C pick h1 h2 h3 h4 h5) w q qS 𝒜 s c).trans ?_
  have S64 : (qS : ℝ) ≤ 2 ^ 64 := by
    have : qS ≤ 2 ^ 64 := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) hn
    exact_mod_cast this
  have N7 : (G.N : ℝ) ≤ 128 := by exact_mod_cast h3
  have Q128 : (hashes G q qS w : ℝ) ≤ 2 ^ 128 := by exact_mod_cast hQ
  have n64 : (requests G qS : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have y0 : 0 ≤ World.rom.stmsis65 (Sessions.toSis (front 𝒜)) := ENNReal.toReal_nonneg
  have l := lattice_le n64 r.2.1 (World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜))) y0
  have p := samplers n64
  have L0 := add_nonneg (abs_nonneg (World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜)))) y0
  unfold Sessions.lattice
  generalize |World.rom.mlwe65 (Sessions.toKey 8.9 6 (front 𝒜))| + World.rom.stmsis65 (Sessions.toSis (front 𝒜)) = L at *
  have Q0 : (0 : ℝ) ≤ hashes G q qS w := by positivity
  generalize (hashes G q qS w : ℝ) = Q at *
  have a1 : (G.N : ℝ) * qS ≤ 128 * 2 ^ 64 := by gcongr
  have a2 : Q ^ 2 ≤ (2 ^ 128) ^ 2 := by gcongr
  have a3 : Q * requests G qS ≤ 2 ^ 128 * 2 ^ 64 := by gcongr
  have a4 : Q * requests G qS / 2 ^ 486 ≤ 1 / 2 ^ 294 := by linarith
  have inner := (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right a4 (1 / 2 ^ 500)) l) (by positivity)).trans
    (mul_le_mul_of_nonneg_right p (by positivity))
  rw [add_assoc (twinTerm 𝒜), add_assoc (twinTerm 𝒜)]
  refine add_le_add le_rfl ((add_le_add le_rfl inner).trans ?_)
  rw [mul_assoc 2 Q]
  linarith
end HelpedWhiteout.Rows
