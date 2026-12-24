import RimeCapped.Levers.Earned.Proof.Rows.Fit
/-! # The terms of the theorem at the rows, and the bound in numbers -/
set_option exponentiation.threshold 600
namespace RimeCapped.Levers.Earned.Rows
open Real Common Levers.Row Num RimeCapped.Rows

/-- The exponent as a rational number, and a lower bound on the divisor in the flip. -/
def powerQ (r : Ints) : ℚ := (1 - 1 / (r.picked.a * (1 - 1 / r.picked.R))) * (1 - 1 / 2 ^ 14)
theorem power_eq (r : Ints) : r.power = powerQ r := by unfold Ints.power powerQ; push_cast; rfl
def gap (r : Ints) (M : ℚ) : ℚ := if r.nk < r.ng then min (M - 1) (r.nk * (M - 1) - 1) else M - 1
theorem shown_ok : ∀ r ∈ rows, (r.nl ≤ 2 ^ 12 ∧ r.T ≤ 17 ∧ r.m ≤ 40) ∧
    (1 / 10 ≤ r.shown.factor ∧ r.shown.factor ≤ 2 ∧ 0 ≤ r.shown.flip ∧ r.shown.flip ≤ 4 ∧ 0 < r.shown.pass) ∧
    (0 < gap r (expDown (r.lm / 2 ^ 16)) ∧ 1 + 1 / gap r (expDown (r.lm / 2 ^ 16)) ≤ expDown (r.shown.flip * lnTwoDown)) ∧
    (r.shown.factor + 204 * (1 - powerQ r) - r.shown.lost ≤ 0 ∧
      expUp ((r.shown.factor + 204 * (1 - powerQ r) - r.shown.lost) * lnTwoDown) ≤ r.shown.pass) ∧
    99 / 100 ≤ 1 - 1 / (r.picked.a * (1 - 1 / r.picked.R) : ℚ) ∧ 0 ≤ 1 / (r.picked.a * (1 - 1 / r.picked.R) : ℚ) := by decide +kernel
theorem qa_eq {r : Ints} (t : Programs r) : ((r.row t).Qa : ℝ) = 2 ^ 44 := by show ((2 ^ 44 : ℕ) : ℝ) = _; norm_num

/-- The small terms are collected, for Λ_s up to 2^-14 and ε₃ up to 2^-250. -/
theorem gather {δ Λ x L E key target s φ α F : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2 ^ 250) (hΛ : Λ ≤ 1 / 2 ^ 14) (x0 : 0 ≤ x) (x1 : x ≤ 58 / 2 ^ 130)
    (hL : L ≤ F * log 2 - 1 / 2 ^ 13) (hE : E ≤ 1 / 2 ^ 98) (k0 : 0 ≤ key) (t0 : 0 ≤ target) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 2 ^ 250) (φ1 : 1 ≤ φ)
    (φ2 : φ ≤ 16) (α0 : 99 / 100 ≤ α) (α1 : α ≤ 1) (F0 : 1 / 10 ≤ F) (F2 : F ≤ 2) :
    δ + 1 / 2 ^ 249 + exp Λ * (x + exp L * (exp E * (key + 2 * s + (δ + s + φ * (target + s)))) ^ α) ^ (1 - 1 / 2 ^ 14 : ℝ) ≤
      1 / 2 ^ 124 + 2 ^ F * (key ^ (α * (1 - 1 / 2 ^ 14)) + φ * target ^ (α * (1 - 1 / 2 ^ 14))) := by
  have l2 := log_two_gt_d9; have φ0 : 0 ≤ φ := by linarith
  have k := spread (β := 1 - 1 / 2 ^ 14) (d := δ + s) x0 hL (by nlinarith) hE (by norm_num) k0 t0 s0 (by positivity) φ1 (by linarith) α1
    (by norm_num) (by norm_num)
  rw [show key + s + (δ + s + s + φ * (target + s)) = key + 2 * s + (δ + s + φ * (target + s)) by ring] at k
  have y := small_power (x := δ + s + (2 + φ) * s) (p := α * (1 - 1 / 2 ^ 14)) (by positivity)
    (by nlinarith [mul_le_mul (add_le_add (le_refl 2) φ2) s1 s0 (by norm_num)]) (by nlinarith)
  have hF : exp (1 / 2 ^ 14) * exp (F * log 2 - 1 / 2 ^ 13 + 1 / 2 ^ 98) ≤ 2 ^ F := by rw [← exp_add, two_rpow, exp_le_exp]; linarith
  have F4 : (2 : ℝ) ^ F ≤ 4 := (rpow_le_rpow_of_exponent_le one_le_two F2).trans (by norm_num)
  have e : exp (1 / 2 ^ 14 : ℝ) ≤ 1.001 := by
    have := (abs_le.1 (abs_exp_sub_one_le (x := 1 / 2 ^ 14) (by rw [abs_of_nonneg] <;> norm_num))).2
    rw [abs_of_nonneg (by norm_num)] at this; norm_num at this ⊢; linarith
  have g := mul_le_mul (exp_le_exp.2 hΛ) k (by positivity) (exp_pos _).le
  have z := mul_le_mul hF (add_le_add (le_refl (key ^ (α * (1 - 1 / 2 ^ 14)) + φ * target ^ (α * (1 - 1 / 2 ^ 14)))) y) (by positivity) (by positivity)
  have u := mul_le_mul e (key_power x0 x1) (rpow_nonneg x0 _) (by norm_num)
  rw [mul_add (exp (1 / 2 ^ 14)), ← mul_assoc (exp (1 / 2 ^ 14))] at g
  rw [mul_add (2 ^ F)] at z
  linarith

section
variable {r : Ints} (hr : r ∈ rows) (t : Programs r) {n f : ℝ}
include hr
theorem key_le (ho : Offers) (ht : Last) : 0 ≤ overTerm (r.row t) ∧ overTerm (r.row t) ≤ 1 / 2 ^ 126 := by
  have a := ho r hr t; have b := ht r hr t; have c := Levers.Rows.offers_nonneg (r.row t); have d := Levers.Rows.topRate_nonneg (r.row t)
  have e : (0 : ℝ) ≤ r.ng * 2 ^ 44 := by positivity
  rw [overTerm, qa_eq, show ((r.row t).g : ℕ) = r.ng from PNat.toPNat'_coe (counts_pos r hr).1]
  exact ⟨by positivity, le_trans (by nlinarith [mul_le_mul_of_nonneg_left a (mul_nonneg e d)]) b⟩
omit hr in
theorem draw_le (h : n + f ≤ 1 / 2 ^ 59) : drawLoss (r.choice n f) (r.row t) ≤ 1 / 2 ^ 14 := by
  rw [drawLoss, qa_eq]
  show (2816 / 2 ^ 80 : ℝ) + 2 ^ 44 * (n + f + 1 / 2 ^ 500) ≤ _
  have : (1 : ℝ) / 2 ^ 500 ≤ 1 / 2 ^ 70 := half_pow_le (by norm_num)
  linarith
omit hr in
theorem end_le : endLoss (r.choice n f) (r.row t) ≤ 1 / 2 ^ 98 := by
  have b := e1_near r n f
  rw [endLoss, qa_eq]
  linarith [b.2]
theorem flip_le : 1 ≤ flip (r.row t) .released ∧ flip (r.row t) .released ≤ 2 ^ (r.shown.flip : ℝ) := by
  obtain ⟨-, ⟨-, -, f0, f4, -⟩, ⟨k1, k2⟩, -⟩ := shown_ok r hr
  obtain ⟨g0, k0, -⟩ := counts_pos r hr
  have d := expDown_le (x := r.shown.flip * lnTwoDown) (by have : 0 ≤ r.shown.flip * lnTwoDown := mul_nonneg f0 (by norm_num [lnTwoDown])
                                                           linarith)
  have k1' := (Rat.cast_lt (K := ℝ)).2 k1; have k2' := (Rat.cast_le (K := ℝ)).2 k2
  have M := expDown_lm r
  have e : ((r.row t).k < (r.row t).g) = (r.nk < r.ng) := by
    rw [← PNat.coe_lt_coe, show ((r.row t).k : ℕ) = r.nk from PNat.toPNat'_coe k0, show ((r.row t).g : ℕ) = r.ng from PNat.toPNat'_coe g0]
  have le : (gap r (expDown (r.lm / 2 ^ 16)) : ℝ) ≤ if (r.row t).k < (r.row t).g then min ((r.row t).M - 1) ((r.row t).k * ((r.row t).M - 1) - 1)
      else (r.row t).M - 1 := by
    simp only [e, gap, show ((r.row t).k : ℕ) = r.nk from PNat.toPNat'_coe k0]
    split_ifs
    · rw [Rat.cast_min, Rat.cast_sub, Rat.cast_sub, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast]; gcongr
    · rw [Rat.cast_sub, Rat.cast_one]; gcongr
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_one] at k2'
  rw [Rat.cast_zero] at k1'
  rw [Rat.cast_mul] at d
  refine ⟨le_add_of_nonneg_right (one_div_nonneg.2 (k1'.le.trans le)), (add_le_add le_rfl (one_div_le_one_div_of_le k1' le)).trans ?_⟩
  rw [two_rpow]
  exact k2'.trans (d.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left lnTwoDown_le (by exact_mod_cast f0))))
theorem level_le : 2 ^ (r.shown.factor : ℝ) * (1 / 2 ^ 204) ^ r.power / r.shown.pass ≤ (2 : ℝ) ^ (r.shown.lost - 204 : ℝ) := by
  obtain ⟨-, ⟨-, -, -, -, p0⟩, -, ⟨k1, k2⟩, -⟩ := shown_ok r hr
  have u := exp_le_expUp (x := (r.shown.factor + 204 * (1 - powerQ r) - r.shown.lost) * lnTwoDown)
    ((mul_nonpos_of_nonpos_of_nonneg k1 (by norm_num [lnTwoDown])).trans_lt (by norm_num))
  have k1' := (Rat.cast_le (K := ℝ)).2 k1; have k2' := (Rat.cast_le (K := ℝ)).2 k2
  push_cast at u k1'
  have e : (1 / 2 ^ 204 : ℝ) = 2 ^ (-204 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  rw [div_le_iff₀ (by exact_mod_cast p0), e, ← rpow_mul zero_le_two, power_eq, two_rpow, two_rpow, two_rpow, ← exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.trans k2') (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonpos_left lnTwoDown_le k1']
theorem old_le {Qh : ℕ} (h : Qh ≤ 2 ^ 128) : 0 ≤ oldTerm (r.row t) (r.choice n f) Qh ∧ oldTerm (r.row t) (r.choice n f) Qh ≤ 1 / 2 ^ 130 := by
  have b := e1_near r n f; have m := (shown_ok r hr).1.2.2
  have h' : (Qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have G : (r.nl : ℝ) ≤ 2 ^ 12 := by exact_mod_cast (shown_ok r hr).1.1
  have a' : (r.nl : ℝ) * 2 ^ 44 ≤ 2 ^ 56 := by linarith
  have e : (16 : ℝ) ^ (((5 * r.m : ℕ) : ℤ) - 1536) ≤ 1 / 2 ^ 400 :=
    (zpow_le_zpow_right₀ (by norm_num) (show _ ≤ (-100 : ℤ) by omega)).trans (by norm_num)
  have e4 : (r.choice n f).e1 ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith [b.1]) (by norm_num at b; linarith [b.2]) 4
  have e0 : 0 ≤ (r.choice n f).e1 ^ 4 := pow_nonneg (by linarith [b.1]) 4
  rw [oldTerm, qa_eq]
  refine ⟨by positivity, le_trans (mul_le_mul (mul_le_mul (mul_le_mul a' (add_le_add h' a') (by positivity) (by norm_num)) e4 e0 (by norm_num)) e
    (by positivity) (by norm_num)) (by norm_num)⟩
theorem front_le {Qh k : ℕ} (h : Qh ≤ 2 ^ 128) (hk : k ≤ 2 ^ 64) : onceTerm Qh k + guessTerm (r.row t) Qh k ≤ 1 / 2 ^ 189 := by
  have T : (r.T : ℝ) ≤ 17 := by exact_mod_cast (shown_ok r hr).1.2.1
  have h' : (Qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have k' : (k : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hk
  rw [guessTerm, qa_eq]
  unfold onceTerm
  calc _ ≤ ((2 ^ 64) ^ 2 / 2 ^ 385 + 3 * (2 ^ 128) ^ 2 / 2 ^ 513 + (2 ^ 64 * 2 ^ 128 / 2 ^ 382 + 2 * 17 * 2 ^ 44 * 2 ^ 128 / 2 ^ 512) : ℝ) := by
        gcongr
    _ ≤ _ := by norm_num
theorem core_le (ho : Offers) (ht : Last) (hk : Costs) (h : n + f ≤ 1 / 2 ^ 59) (w : Win) {Qh : ℕ} (hQ : Qh ≤ 2 ^ 128) {key target : ℝ}
    (k0 : 0 ≤ key) (t0 : 0 ≤ target) : coreBound (r.choice n f) (r.row t) w Qh key target ≤
      1 / 2 ^ 124 + 2 ^ (r.shown.factor : ℝ) * (key ^ r.power + flip (r.row t) w * target ^ r.power) := by
  obtain ⟨-, ⟨f0, f2, -, f4, -⟩, -, -, a1, a2⟩ := shown_ok r hr
  have a1' := (Rat.cast_le (K := ℝ)).2 a1; have a2' := (Rat.cast_le (K := ℝ)).2 a2
  have f0' := (Rat.cast_le (K := ℝ)).2 f0; have f2' := (Rat.cast_le (K := ℝ)).2 f2; have f4' := (Rat.cast_le (K := ℝ)).2 f4
  push_cast at a1' a2' f0' f2' f4'
  have o := key_le hr t ho ht; have d := old_le (n := n) (f := f) hr t hQ
  have φ : 1 ≤ flip (r.row t) w ∧ flip (r.row t) w ≤ 16 := by
    cases w
    · exact ⟨le_rfl, by show (1 : ℝ) ≤ 16; norm_num⟩
    · exact ⟨(flip_le hr t).1, (flip_le hr t).2.trans ((rpow_le_rpow_of_exponent_le one_le_two f4').trans (by norm_num))⟩
  have s : 0 ≤ stopTerm (r.row t) ∧ stopTerm (r.row t) ≤ 1 / 2 ^ 250 := by rw [stopTerm, qa_eq]; constructor <;> norm_num
  have x0 : (0 : ℝ) ≤ (((40 : ℕ) : ℝ) + 1) / 2 ^ 130 + overTerm (r.row t) + oldTerm (r.row t) (r.choice n f) Qh := by
    have := o.1; have := d.1; positivity
  exact gather (div_nonneg zero_le_one (pow_nonneg zero_le_two _)) (half_pow_le (by norm_num)) (draw_le t h) x0
    (by have := o.2; have := d.2; norm_num at *; linarith) (hk r hr t n f).2 (end_le t) k0 t0 s.1 s.2 φ.1 φ.2 a1' (sub_le_self _ a2') f0' f2'
end

theorem rowsFit_of (hs : Smooth) (hc : Coarse) (hf : Fine) (hl : Levels) (hk : Costs) : RowsFit := fun r hr t ht =>
  ⟨fit_of hs hc hf hl hk r hr t ht, priced r hr t, (flip_le hr t).2, level_le hr⟩
theorem figures_of (hu : Earned.Unforgeable) (hf : RowsFit) (ho : Offers) (ht : Last) (hk : Costs) : Figures := by
  intro r hr t hs n f h D hD U i w 𝒜 q k hc hQ hn
  obtain ⟨F, P, -⟩ := hf r hr t hs
  refine (hu _ _ (F n f) _ _ P D hD U i w 𝒜 q k hc).1.trans (add_le_add (front_le hr t hQ (show 4 * k ≤ _ by omega)) ?_)
  exact div_le_div_of_nonneg_right (core_le hr t ho ht hk h w hQ (by unfold keyTerm; rw [if_neg (by simp)]; exact abs_nonneg _)
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
end RimeCapped.Levers.Earned.Rows
