import RimeCapped.Proof.Rows.Losses
import Mathlib.Analysis.MeanInequalitiesPow
/-! # Theorem 1 in numbers -/
set_option exponentiation.threshold 600
namespace RimeCapped.Rows
open Real Common Row Num

theorem exp_rpow_le {a b p : ℝ} (h : a ≤ b) (hb : 0 ≤ b) (p0 : 0 ≤ p) (p1 : p ≤ 1) : exp a ^ p ≤ exp b := by
  rw [← exp_mul, exp_le_exp]; nlinarith
/-- The powers are spread over the terms. -/
theorem spread {x L L' E E' key target s d φ α β : ℝ} (x0 : 0 ≤ x) (hL : L ≤ L') (L0 : 0 ≤ L') (hE : E ≤ E') (E0 : 0 ≤ E') (k0 : 0 ≤ key)
    (t0 : 0 ≤ target) (s0 : 0 ≤ s) (d0 : 0 ≤ d) (φ1 : 1 ≤ φ) (α0 : 0 ≤ α) (α1 : α ≤ 1) (β0 : 0 ≤ β) (β1 : β ≤ 1) :
    (x + exp L * (exp E * (key + s + (d + s + φ * (target + s)))) ^ α) ^ β ≤
      x ^ β + exp (L' + E') * (key ^ (α * β) + φ * target ^ (α * β) + (d + (2 + φ) * s) ^ (α * β)) := by
  have φ0 : 0 ≤ φ := by linarith
  have p0 : 0 ≤ α * β := mul_nonneg α0 β0
  have p1 : α * β ≤ 1 := mul_le_one₀ α1 β0 β1
  refine (rpow_add_le_add_rpow x0 (by positivity) β0 β1).trans (add_le_add le_rfl ?_)
  rw [mul_rpow (exp_pos _).le (by positivity), ← rpow_mul (by positivity), mul_rpow (exp_pos _).le (by positivity), ← mul_assoc, exp_add]
  refine mul_le_mul (mul_le_mul (exp_rpow_le hL L0 β0 β1) (exp_rpow_le hE E0 p0 p1) (by positivity) (exp_pos _).le) ?_ (by positivity) (by positivity)
  rw [show key + s + (d + s + φ * (target + s)) = key + φ * target + (d + (2 + φ) * s) by ring]
  refine (rpow_add_le_add_rpow (by positivity) (by positivity) p0 p1).trans (add_le_add ?_ le_rfl)
  refine (rpow_add_le_add_rpow k0 (by positivity) p0 p1).trans (add_le_add le_rfl ?_)
  rw [mul_rpow φ0 t0]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le φ1 p1).trans_eq (rpow_one φ)) (by positivity)

theorem key_power {x : ℝ} (x0 : 0 ≤ x) (h : x ≤ 58 / 2 ^ 130) : x ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ 59 / 2 ^ 130 := by
  refine (rpow_le_rpow x0 h (by norm_num)).trans ?_
  have l : -91 ≤ log (58 / 2 ^ 130 : ℝ) := by
    have a : log (1 / 2 ^ 130 : ℝ) ≤ log (58 / 2 ^ 130) := log_le_log (by norm_num) (by norm_num)
    rw [one_div, log_inv, log_pow] at a
    have := log_two_lt_d9; push_cast at a; linarith
  have e : exp (91 / 2 ^ 14 : ℝ) ≤ 1.012 := by
    have := (abs_le.1 (abs_exp_sub_one_le (x := 91 / 2 ^ 14) (by rw [abs_of_nonneg] <;> norm_num))).2
    rw [abs_of_nonneg (by norm_num)] at this; norm_num at this ⊢; linarith
  rw [rpow_def_of_pos (by norm_num), mul_sub, mul_one, sub_eq_add_neg, exp_add, exp_log (by norm_num)]
  refine (mul_le_mul_of_nonneg_left ((exp_le_exp.2 (by linarith)).trans e) (by norm_num)).trans (by norm_num)
theorem small_power {x p : ℝ} (x0 : 0 ≤ x) (h : x ≤ 1 / 2 ^ 198) (p0 : 98 / 100 ≤ p) : x ^ p ≤ 1 / 2 ^ 190 := by
  refine (rpow_le_rpow x0 h (by linarith)).trans ?_
  rw [show (1 / 2 ^ 198 : ℝ) = 2 ^ (-198 : ℝ) by rw [rpow_neg zero_le_two, one_div]; norm_num,
    show (1 / 2 ^ 190 : ℝ) = 2 ^ (-190 : ℝ) by rw [rpow_neg zero_le_two, one_div]; norm_num, ← rpow_mul zero_le_two]
  exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)

/-- The small terms are collected. -/
theorem gather {δ Λ x L E key target s φ α F : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2 ^ 200) (hΛ : Λ ≤ 1 / 2 ^ 24) (x0 : 0 ≤ x) (x1 : x ≤ 58 / 2 ^ 130)
    (hL : L ≤ F * log 2 - 1 / 2 ^ 23) (hE : E ≤ 1 / 2 ^ 98) (k0 : 0 ≤ key) (t0 : 0 ≤ target) (s0 : 0 ≤ s) (s1 : s ≤ 1 / 2 ^ 260) (φ1 : 1 ≤ φ)
    (φ2 : φ ≤ 16) (α0 : 99 / 100 ≤ α) (α1 : α ≤ 1) (F0 : 1 / 10 ≤ F) (F2 : F ≤ 2) :
    δ + 1 / 2 ^ 250 + exp Λ * (x + exp L * (exp E * (key + s + (δ + s + φ * (target + s)))) ^ α) ^ (1 - 1 / 2 ^ 14 : ℝ) ≤
      1 / 2 ^ 124 + 2 ^ F * (key ^ (α * (1 - 1 / 2 ^ 14)) + φ * target ^ (α * (1 - 1 / 2 ^ 14))) := by
  have l2 := log_two_gt_d9; have φ0 : 0 ≤ φ := by linarith
  have k := spread (β := 1 - 1 / 2 ^ 14) x0 hL (by nlinarith) hE (by norm_num) k0 t0 s0 δ0 φ1 (by linarith) α1 (by norm_num) (by norm_num)
  have y := small_power (x := δ + (2 + φ) * s) (p := α * (1 - 1 / 2 ^ 14)) (by positivity)
    (by nlinarith [mul_le_mul (add_le_add (le_refl 2) φ2) s1 s0 (by norm_num)]) (by nlinarith)
  have hF : exp (1 / 2 ^ 24) * exp (F * log 2 - 1 / 2 ^ 23 + 1 / 2 ^ 98) ≤ 2 ^ F := by rw [← exp_add, two_rpow, exp_le_exp]; linarith
  have F4 : (2 : ℝ) ^ F ≤ 4 := (rpow_le_rpow_of_exponent_le one_le_two F2).trans (by norm_num)
  have e : exp (1 / 2 ^ 24 : ℝ) ≤ 1.001 := by
    have := (abs_le.1 (abs_exp_sub_one_le (x := 1 / 2 ^ 24) (by rw [abs_of_nonneg] <;> norm_num))).2
    rw [abs_of_nonneg (by norm_num)] at this; norm_num at this ⊢; linarith
  have g := mul_le_mul (exp_le_exp.2 hΛ) k (by positivity) (exp_pos _).le
  have z := mul_le_mul hF (add_le_add (le_refl (key ^ (α * (1 - 1 / 2 ^ 14)) + φ * target ^ (α * (1 - 1 / 2 ^ 14)))) y) (by positivity) (by positivity)
  have u := mul_le_mul e (key_power x0 x1) (rpow_nonneg x0 _) (by norm_num)
  rw [mul_add (exp (1 / 2 ^ 24)), ← mul_assoc (exp (1 / 2 ^ 24))] at g
  rw [mul_add (2 ^ F)] at z
  linarith

variable {r : Ints} (hr : r ∈ rows) (t : Tests r) {n f : ℝ}
include hr
theorem old_le {Qh : ℕ} (h : Qh ≤ 2 ^ 128) : 0 ≤ oldTerm (r.row t) (r.choice n f) Qh ∧ oldTerm (r.row t) (r.choice n f) Qh ≤ 1 / 2 ^ 130 := by
  have a := qa_le hr; have b := e1_near r n f; have m := (shown_ok r hr).1.2.2.1
  have h' : (Qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have e : (16 : ℝ) ^ (6 * (r.m : ℤ) - 1536) ≤ 1 / 2 ^ 400 :=
    (zpow_le_zpow_right₀ (by norm_num) (show _ ≤ (-100 : ℤ) by omega)).trans (by norm_num)
  have e4 : (r.choice n f).e1 ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith [b.1]) (by norm_num at b; linarith [b.2]) 4
  have e0 : 0 ≤ (r.choice n f).e1 ^ 4 := pow_nonneg (by linarith [b.1]) 4
  unfold oldTerm
  refine ⟨by positivity, le_trans (mul_le_mul (mul_le_mul (mul_le_mul a (add_le_add h' a) (by positivity) (by norm_num)) e4 e0 (by norm_num)) e
    (by positivity) (by norm_num)) (by norm_num)⟩
theorem front_le {Qh k : ℕ} (h : Qh ≤ 2 ^ 128) (hk : k ≤ 2 ^ 64) : onceTerm Qh k + guessTerm (r.row t) Qh k ≤ 1 / 2 ^ 189 := by
  have a := qa_le hr; have T : (r.T : ℝ) ≤ 17 := by exact_mod_cast (shown_ok r hr).1.2.1
  have h' : (Qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have k' : (k : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hk
  unfold onceTerm guessTerm
  calc _ ≤ ((2 ^ 64) ^ 2 / 2 ^ 385 + 3 * (2 ^ 128) ^ 2 / 2 ^ 513 + (2 ^ 64 * 2 ^ 128 / 2 ^ 382 + 2 * 17 * (2 ^ 35 * 53 / 100) * 2 ^ 128 / 2 ^ 512) : ℝ) := by
        gcongr
    _ ≤ _ := by norm_num
theorem core_le (ho : Offers) (ht : Top) (hk : Costs) (h : n + f ≤ 1 / 2 ^ 59) (w : Win) {Qh : ℕ} (hQ : Qh ≤ 2 ^ 128) {key target : ℝ}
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
  have s : 0 ≤ stopTerm (r.row t) ∧ stopTerm (r.row t) ≤ 1 / 2 ^ 260 :=
    ⟨by unfold stopTerm; positivity, (div_le_div_of_nonneg_right (qa_le hr) (by norm_num)).trans (by norm_num)⟩
  have x0 : (0 : ℝ) ≤ (((40 : ℕ) : ℝ) + 1) / 2 ^ 130 + overTerm (r.row t) + oldTerm (r.row t) (r.choice n f) Qh := by
    have := o.1; have := d.1; positivity
  exact gather (div_nonneg zero_le_one (pow_nonneg zero_le_two _)) (half_pow_le (by norm_num)) (draw_le hr t h) x0
    (by have := o.2; have := d.2; norm_num at *; linarith) (hk r hr t n f).2 (end_le hr t) k0 t0 s.1 s.2 φ.1 φ.2 a1' (sub_le_self _ a2') f0' f2'
omit hr

theorem figures_of (hu : Unforgeable) (hf : RowsFit) (ho : Offers) (ht : Top) (hk : Costs) : Figures := by
  intro r hr t hs n f h D hD i w 𝒜 q k hc hQ hn
  refine (hu _ _ (hf r hr t hs n f) D hD i w 𝒜 q k hc).trans (add_le_add (front_le hr t hQ hn) ?_)
  exact div_le_div_of_nonneg_right (core_le hr t ho ht hk h w hQ (by unfold keyTerm; rw [if_neg (by simp)]; exact abs_nonneg _)
    ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
end RimeCapped.Rows
