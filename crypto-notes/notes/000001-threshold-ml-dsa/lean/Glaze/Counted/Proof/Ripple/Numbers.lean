import Glaze.Counted.Proof.Ripple.Lines
-- Parts of `Glaze.Joined.Proof.Ripple` that read the table, copied for the rows 171 to 178.
/-! # The ripple in numbers -/
noncomputable section
namespace Glaze.Game.Joined.Rip.Few
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
open Glaze.Game.Qty Glaze.Game.Joined.Check Glaze.Proof.Table
variable {L : Line}

/-- A bound on the ripple in units of `2⁻⁶⁰`, and `-100 log₂ ε`. -/
def marks (L : Line) : ℕ × ℕ := (List.lookup L.number [(171, 40927587, 3470), (172, 68123361, 3390), (173, 19036500798, 2580), (174, 2293638, 3880), (175, 15702914083, 2610), (176, 18298562447, 2590), (177, 20085499134, 2570), (178, 21166068400, 2569)]).getD 0
def eps (L : Line) : ℝ := 2 ^ (-((marks L).2 : ℝ) / 100)
theorem total_171 : ∀ L ∈ lines, L.number = 171 → Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := by decide +kernel
theorem total_172 : ∀ L ∈ lines, L.number = 172 → Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := by decide +kernel
theorem total_173 : ∀ L ∈ lines, L.number = 173 → Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := by decide +kernel
theorem total_174 : ∀ L ∈ lines, L.number = 174 → Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := by decide +kernel
theorem total_175 : ∀ L ∈ lines, L.number = 175 → Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := by decide +kernel
theorem total_176 : ∀ L ∈ lines, L.number = 176 → Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := by decide +kernel
theorem total_177 : ∀ L ∈ lines, L.number = 177 → Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := by decide +kernel
theorem total_178 : ∀ L ∈ lines, L.number = 178 → Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := by decide +kernel
theorem total_ok : ∀ L ∈ lines, Num.total L 2 true ≤ (marks L).1 / 2 ^ 60 ∧ Num.total L (48 * (1 + tOf L lnHi)) false ≤ 0.933 / 2 ^ 22 := fun L h => by
  rcases (by decide +kernel : ∀ L ∈ lines, L.number = 171 ∨ L.number = 172 ∨ L.number = 173 ∨ L.number = 174 ∨ L.number = 175 ∨ L.number = 176 ∨ L.number = 177 ∨ L.number = 178) L h with e | e | e | e | e | e | e | e
  exacts [total_171 L h e, total_172 L h e, total_173 L h e, total_174 L h e, total_175 L h e, total_176 L h e, total_177 L h e, total_178 L h e]
theorem marks_ok : ∀ L ∈ lines, (1.001 * ((marks L).1 / 2 ^ 60) ^ 2 : ℚ) ^ 50 * 2 ^ (marks L).2 ≤ 1 ∧ 2569 ≤ (marks L).2 ∧ (marks L).2 ≤ 3900 ∧
    (1 + 24 * (1161 * tOf L lnHi)) * Num.omegaQ L < 1 := by decide +kernel
open Num
theorem omega_cast (h : L ∈ lines) : omega L = omegaQ L := by
  obtain ⟨t, -, -, -, ⟨-, d2⟩, -⟩ := lines_nat L h
  have T : (0 : ℝ) < L.T' := Nat.cast_pos.2 t.1
  have d2 : (12 * 3800 ^ 2 + L.cell ^ 2 : ℝ) * L.T' ≤ 12 * L.dev₂ ^ 2 := by exact_mod_cast d2
  obtain ⟨e1, e2⟩ := dev_squares (L := L) T (by nlinarith)
  rw [omega_eq (lineFacts h).dev, e1, e2, omegaQ]; push_cast; rfl
theorem expoQ_le (h : L ∈ lines) {s : ℝ} {q : ℚ} (s2 : 2 ≤ s) (hs : s ≤ q) (k : ℕ) :
    (0 : ℝ) ≤ expoQ (tOf L lnHi) (lenOf L lnLo) (lenOf L lnHi) (omegaQ L) (L.reserve / 10 ^ 4) q k ∧
    (expoQ (tOf L lnHi) (lenOf L lnLo) (lenOf L lnHi) (omegaQ L) (L.reserve / 10 ^ 4) q k : ℝ) ≤ expo L s (freq k) := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  obtain ⟨f0, f1⟩ := freq_mem
  have t0 := t_nonneg L; have t1 := (t_mem L).2
  obtain ⟨B0, B1⟩ := B_mem h
  have B2 := lenOf_nonneg h
  have sl := slope_mono t0 t1
  have sl0 : 0 ≤ L.t / (1 + L.t) := by positivity
  simp only [expoQ, forceQ_eq, expo, bee, freq_eq]
  push_cast
  rw [← omega_cast h]
  generalize omega L = w at *
  generalize (tOf L lnHi : ℝ) = t' at *
  generalize (lenOf L lnLo : ℝ) = B at *
  generalize (lenOf L lnHi : ℝ) = B' at *
  generalize (q : ℝ) = s' at *
  have hb : (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 ≤ (k * 9.0647202837 * (t' / (1 + t'))) ^ 2 := by gcongr
  have b0 : 0 ≤ (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 := sq_nonneg _
  generalize (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 = b at *
  generalize (k * 9.0647202837 * (t' / (1 + t'))) ^ 2 = b' at *
  have w2 : 0 ≤ 1 - w := by linarith
  have w3 : 0 ≤ w := by linarith
  have s0 : 0 ≤ s := by linarith
  have s1 : 0 < s - 1 := by linarith
  have s1' : 0 < s' - 1 := by linarith
  have s0' : 0 ≤ s' := by linarith
  have b0' : 0 ≤ b' := by linarith
  have t2 : 0 ≤ t' := by linarith
  have top : b * s ^ 2 / (4 * (s - 1)) ≤ b' * s' ^ 2 / (4 * (s' - 1)) := by
    rw [mul_div_assoc, mul_div_assoc]
    refine mul_le_mul hb ?_ (by positivity) b0'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hs) (show 0 ≤ (s - 1) * (s' - 1) - 1 by nlinarith)]
  have top0 : 0 ≤ b * s ^ 2 / (4 * (s - 1)) := by positivity
  have B3 : 0 ≤ L.B := by linarith
  refine ⟨by positivity, ?_⟩
  gcongr
theorem front_le (h : L ∈ lines) (k : ℕ) : (0 : ℝ) ≤ frontQ (tOf L lnLo) (omegaQ L) k ∧ front L (freq k) ≤ exp (-frontQ (tOf L lnLo) (omegaQ L) k) := by
  obtain ⟨w0, w1⟩ := (lineFacts h).omega
  obtain ⟨f0, f1⟩ := freq_mem
  have t0 := tOf_nonneg L
  have sl := slope_mono t0 (t_mem L).1
  have sl0 : (0 : ℝ) ≤ tOf L lnLo / (1 + tOf L lnLo) := by positivity
  simp only [frontQ, forceQ_eq, front, bee, freq_eq]
  push_cast
  rw [← omega_cast h]
  have w2 : 0 ≤ 2 * omega L - omega L ^ 2 := by nlinarith
  have hx : (k * 9.0647202836 * ((tOf L lnLo : ℝ) / (1 + tOf L lnLo))) ^ 2 * (2 * omega L - omega L ^ 2) ≤
      (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 * (2 * omega L - omega L ^ 2) := by gcongr
  have x0 : 0 ≤ (k * 9.0647202836 * ((tOf L lnLo : ℝ) / (1 + tOf L lnLo))) ^ 2 * (2 * omega L - omega L ^ 2) := by positivity
  generalize (k * 9.0647202836 * ((tOf L lnLo : ℝ) / (1 + tOf L lnLo))) ^ 2 * (2 * omega L - omega L ^ 2) = x at *
  generalize (k * (2 * π / log 2) * (L.t / (1 + L.t))) ^ 2 * (2 * omega L - omega L ^ 2) = y at *
  refine ⟨by positivity, ?_⟩
  have l := (le_log_one_add_of_nonneg x0).trans (log_le_log (by linarith) (show 1 + x ≤ 1 + y by linarith))
  have p : 0 < 1 + y := by linarith
  rw [← exp_log (sqrt_pos.2 (sqrt_pos.2 p)), ← exp_neg, ← exp_nat_mul, log_sqrt (sqrt_nonneg _), log_sqrt p.le]
  refine exp_le_exp.2 ?_
  push_cast; linarith
theorem le_total (h : L ∈ lines) {s : ℝ} {q : ℚ} (s2 : 2 ≤ s) (hs : s ≤ q) (gain : Bool) :
    2 * ∑ k ∈ range 128, coef L (k + 1) * ((if gain then front L (freq (k + 1)) else 1) * exp (-expo L s (freq (k + 1)))) ^ L.fewest +
      2 * 4096 * exp (-expo L s (freq 128)) ^ L.fewest ≤ Num.total L q gain := by
  simp only [Num.total, forceQ_eq]
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  push_cast [-Nat.cast_add]
  have n0 : (0 : ℝ) ≤ L.fewest := Nat.cast_nonneg _
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => mul_le_mul (coef_le L k) ?_ ?_ ((coef_mem L _).1.trans (coef_le L k))) (by norm_num))
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  · obtain ⟨e0, e1⟩ := expoQ_le h s2 hs (k + 1)
    obtain ⟨g0, g1⟩ := front_le h (k + 1)
    rw [show ((k + 1 : ℕ) : ℤ) = k + 1 by push_cast; rfl] at e1 g1
    cases gain
    · simp only [Bool.false_eq_true, if_false, one_mul, zero_add]
      rw [← exp_nat_mul, mul_neg]
      exact le_expNeg (by push_cast; exact mul_le_mul_of_nonneg_left e1 n0) (by push_cast; exact mul_nonneg n0 e0)
    · simp only [if_true]
      refine (pow_le_pow_left₀ (by unfold front; positivity) (mul_le_mul_of_nonneg_right g1 (exp_pos _).le) _).trans ?_
      rw [← exp_add, ← exp_nat_mul, ← neg_add, mul_neg]
      exact le_expNeg (by push_cast; exact mul_le_mul_of_nonneg_left (by linarith) n0) (by push_cast; exact mul_nonneg n0 (add_nonneg g0 e0))
  · split_ifs
    · unfold front; positivity
    · positivity
  · obtain ⟨e0, e1⟩ := expoQ_le h s2 hs 128
    rw [← exp_nat_mul, mul_neg]
    exact le_expNeg (by push_cast; exact mul_le_mul_of_nonneg_left e1 n0) (by push_cast; exact mul_nonneg n0 e0)
theorem second (h : L ∈ lines) : 2 * ∑ k ∈ range 128, coef L (k + 1) * (front L (freq (k + 1)) * exp (-expo L 2 (freq (k + 1)))) ^ L.fewest +
    2 * 4096 * exp (-expo L 2 (freq 128)) ^ L.fewest ≤ (marks L).1 / 2 ^ 60 := by
  have a := le_total h (s := 2) (q := 2) le_rfl (by norm_num) true
  simp only [if_true] at a
  exact a.trans ((Rat.cast_le.2 (total_ok L h).1).trans_eq (by push_cast; rfl))
theorem high (h : L ∈ lines) : 2 * ∑ k ∈ range 128, coef L (k + 1) * exp (-expo L (48 * (1 + L.t)) (freq (k + 1))) ^ L.fewest +
    2 * 4096 * exp (-expo L (48 * (1 + L.t)) (freq 128)) ^ L.fewest ≤ 0.933 / 2 ^ 22 := by
  have a := le_total h (s := 48 * (1 + L.t)) (q := 48 * (1 + tOf L lnHi)) (by linarith [t_nonneg L]) (by push_cast; linarith [(t_mem L).2]) false
  simp only [Bool.false_eq_true, if_false, one_mul] at a
  exact a.trans ((Rat.cast_le.2 (total_ok L h).2).trans_eq (by norm_num))
theorem eps_sq (h : L ∈ lines) : 1.001 * ((marks L).1 / 2 ^ 60 : ℝ) ^ 2 ≤ eps L ^ 2 := by
  have a : (1.001 * ((marks L).1 / 2 ^ 60) ^ 2 : ℝ) ^ 50 * 2 ^ (marks L).2 ≤ 1 := by have := (Rat.cast_le (K := ℝ)).2 (marks_ok L h).1; push_cast at this; norm_num at this ⊢; exact this
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 50 ≠ 0 by norm_num)).1 ?_
  rw [eps, ← pow_mul, ← rpow_natCast (2 ^ _ : ℝ), ← rpow_mul two_pos.le, show -((marks L).2 : ℝ) / 100 * (2 * 50 : ℕ) = -((marks L).2 : ℕ) by push_cast; ring, rpow_neg two_pos.le, rpow_natCast,
    ← one_div, le_div_iff₀ (by positivity)]
  exact a
theorem eps_mem (h : L ∈ lines) : 2⁻¹ ^ 39 ≤ eps L ∧ eps L ≤ 2⁻¹ ^ 18 / 200 := by
  obtain ⟨-, a, b, -⟩ := marks_ok L h
  have a : (2569 : ℝ) ≤ (marks L).2 := by exact_mod_cast a
  have b : ((marks L).2 : ℝ) ≤ 3900 := by exact_mod_cast b
  constructor
  · rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
    exact rpow_le_rpow_of_exponent_le one_le_two (by push_cast; linarith)
  · refine (rpow_le_rpow_of_exponent_le one_le_two (show _ ≤ -((2569 : ℕ) : ℝ) / (100 : ℕ) by push_cast; linarith)).trans ?_
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) (show 100 ≠ 0 by norm_num)).1 ?_
    rw [← rpow_natCast (2 ^ _ : ℝ), ← rpow_mul two_pos.le, div_mul_cancel₀ _ (by norm_num), rpow_neg two_pos.le, rpow_natCast]
    simpa only [Rat.cast_inv, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 (show ((2 ^ 2569)⁻¹ : ℚ) ≤ (2⁻¹ ^ 18 / 200) ^ 100 by decide +kernel)
/-- The tilted covariances stay above `ω² Σ`. -/
theorem narrow (h : L ∈ lines) {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ freq 128) : (1 + 24 * (1 + L.t) * √(bee L φ)) * omega L < 1 := by
  obtain ⟨w0, -⟩ := (lineFacts h).omega
  obtain ⟨t0, -⟩ := (lineFacts h).t
  have f : φ ≤ 1161 := h1.trans (by rw [show (128 : ℤ) = (128 : ℕ) by rfl, freq_eq]; push_cast; linarith [freq_mem.2])
  have p : 0 < 1 + L.t := by linarith
  rw [bee, sqrt_sq (mul_nonneg h0 (div_nonneg (by linarith) p.le)), show 24 * (1 + L.t) * (φ * (L.t / (1 + L.t))) = 24 * (φ * L.t) by field_simp]
  have a : φ * L.t ≤ 1161 * tOf L lnHi := mul_le_mul f (t_mem L).2 (by linarith) (by norm_num)
  have b : (1 + 24 * (1161 * tOf L lnHi)) * (omegaQ L : ℝ) < 1 := by exact_mod_cast (Rat.cast_lt (K := ℝ)).2 (marks_ok L h).2.2.2
  rw [← omega_cast h] at b
  exact (mul_le_mul_of_nonneg_right (by linarith) (by linarith)).trans_lt b

end Glaze.Game.Joined.Rip.Few
