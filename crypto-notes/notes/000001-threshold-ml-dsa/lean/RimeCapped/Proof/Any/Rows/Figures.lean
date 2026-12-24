import RimeCapped.Proof.Any.Rows.Losses
/-! # Theorem 1 for any signer set in numbers -/
set_option exponentiation.threshold 600
namespace RimeCapped.Any.Rows
open Real Common Row
open RimeCapped.Rows (two_rpow small_power half_pow_le e1_near)

/-- The small terms are collected. -/
theorem gather {δ g Λ S x L E key target s φ α F : ℝ} (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 2 ^ 200) (g1 : g ≤ 42 / 2 ^ 130) (hΛ : Λ ≤ S - 1 / 2 ^ 98)
    (S1 : S ≤ 1 / 2 ^ 12) (x0 : 0 ≤ x) (x1 : x ≤ 17 / 2 ^ 130) (hL : L ≤ F * log 2 - S) (hE : E ≤ 1 / 2 ^ 98) (k0 : 0 ≤ key) (t0 : 0 ≤ target)
    (s0 : 0 ≤ s) (s1 : s ≤ 1 / 2 ^ 250) (φ1 : 1 ≤ φ) (φ2 : φ ≤ 16) (α0 : 99 / 100 ≤ α) (α1 : α ≤ 1) (F0 : 1 / 10 ≤ F) (F2 : F ≤ 2) :
    δ + 1 / 2 ^ 250 + g + exp Λ * (x + exp L * (exp E * (key + s + (δ + s + φ * (target + s)))) ^ α) ^ (1 - 1 / 2 ^ 14 : ℝ) ≤
      63 / 2 ^ 130 + 2 ^ F * (key ^ (α * (1 - 1 / 2 ^ 14)) + φ * target ^ (α * (1 - 1 / 2 ^ 14))) := by
  have l2 := log_two_gt_d9; have φ0 : 0 ≤ φ := by linarith
  have k := RimeCapped.Rows.spread (β := 1 - 1 / 2 ^ 14) x0 hL (by nlinarith) hE (by norm_num) k0 t0 s0 δ0 φ1 (by linarith) α1 (by norm_num) (by norm_num)
  have y := small_power (x := δ + (2 + φ) * s) (p := α * (1 - 1 / 2 ^ 14)) (by positivity)
    (by nlinarith [mul_le_mul (add_le_add (le_refl 2) φ2) s1 s0 (by norm_num)]) (by nlinarith)
  have hF : exp Λ * exp (F * log 2 - S + 1 / 2 ^ 98) ≤ 2 ^ F := by rw [← exp_add, two_rpow, exp_le_exp]; linarith
  have F4 : (2 : ℝ) ^ F ≤ 4 := (rpow_le_rpow_of_exponent_le one_le_two F2).trans (by norm_num)
  have a := mul_le_mul_of_nonneg_left k (exp_pos Λ).le
  have z := mul_le_mul hF (add_le_add (le_refl (key ^ (α * (1 - 1 / 2 ^ 14)) + φ * target ^ (α * (1 - 1 / 2 ^ 14)))) y) (by positivity) (by positivity)
  have u := mul_le_mul (exp_small (x := Λ) (by linarith [show (0 : ℝ) ≤ 1 / 2 ^ 98 by norm_num])) (near_power x0 (by norm_num) x1)
    (rpow_nonneg x0 _) (by norm_num)
  rw [mul_add (exp Λ), ← mul_assoc (exp Λ)] at a
  rw [mul_add (2 ^ F)] at z
  linarith

variable {r : Ints} (hr : r ∈ rows) (t : Tests r) (C : {U : Finset (Fin r.shape.N) // U.card = r.T - 1}) {n f : ℝ}
include hr
theorem old_le {Qh : ℕ} (h : Qh ≤ 2 ^ 128) :
    0 ≤ oldTerm (r.choice n f) (r.sharing t C) Qh ∧ oldTerm (r.choice n f) (r.sharing t C) Qh ≤ 1 / 2 ^ 130 := by
  have a := attempts_le hr t C; have b := e1_near r.toInts n f; have m := (shown_ok r hr).1.2.2.1
  have h' : (Qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have e : (16 : ℝ) ^ (6 * (r.m : ℤ) - 1536) ≤ 1 / 2 ^ 400 :=
    (zpow_le_zpow_right₀ (by norm_num) (show _ ≤ (-100 : ℤ) by omega)).trans (by norm_num)
  have e4 : (r.toInts.choice n f).e1 ^ 4 ≤ 2 ^ 4 := pow_le_pow_left₀ (by linarith [b.1]) (by norm_num at b; linarith [b.2]) 4
  have e0 : 0 ≤ (r.toInts.choice n f).e1 ^ 4 := pow_nonneg (by linarith [b.1]) 4
  have z : (0 : ℝ) ≤ Qh + holders (r.sharing t C) * r.Qa := by positivity
  have z' : (0 : ℝ) ≤ (16 : ℝ) ^ (6 * (r.m : ℤ) - 1536) := by positivity
  exact ⟨mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) z) e0) z', le_trans
    (mul_le_mul (mul_le_mul (mul_le_mul a (add_le_add h' a) z (by norm_num)) e4 e0 (by norm_num)) e z' (by norm_num)) (by norm_num)⟩
theorem front_le {Qh k : ℕ} (h : Qh ≤ 2 ^ 128) (hk : k ≤ 2 ^ 64) : onceTerm Qh k + guessTerm (r.sharing t C) Qh k ≤ 1 / 2 ^ 130 := by
  have a := attempts_le hr t C; have T : (r.T : ℝ) ≤ 7 := by exact_mod_cast (shown_ok r hr).1.2.1
  have h' : (Qh : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h
  have k' : (k : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hk
  show onceTerm Qh k + (k * Qh / 2 ^ 382 + 2 * r.T * holders (r.sharing t C) * r.Qa * Qh / 2 ^ 512 + holders (r.sharing t C) * r.Qa / 2 ^ 256 : ℝ) ≤ _
  rw [mul_assoc (2 * r.T : ℝ), onceTerm]
  have z : (0 : ℝ) ≤ holders (r.sharing t C) * r.Qa := by positivity
  generalize (holders (r.sharing t C) * r.Qa : ℝ) = y at a z
  calc _ ≤ ((2 ^ 64) ^ 2 / 2 ^ 385 + 3 * (2 ^ 128) ^ 2 / 2 ^ 513 +
        (2 ^ 64 * 2 ^ 128 / 2 ^ 382 + 2 * 7 * 2 ^ 47 * 2 ^ 128 / 2 ^ 512 + 2 ^ 47 / 2 ^ 256) : ℝ) := by gcongr
    _ ≤ _ := by norm_num
theorem core_le (ho : Offers) (ht : Top) (hk : Costs) (h : n + f ≤ 1 / 2 ^ 59) (w : Win) {Qh : ℕ} (hQ : Qh ≤ 2 ^ 128) {key target : ℝ}
    (k0 : 0 ≤ key) (t0 : 0 ≤ target) : coreBound (r.choice n f) r.shape.ℓ (r.sharing t C) w Qh key target ≤
      63 / 2 ^ 130 + 2 ^ (r.shown.factor : ℝ) * (key ^ r.power + flip (r.row t) w * target ^ r.power) := by
  obtain ⟨-, ⟨f0, f2, -, f4, -⟩, -, -, a1, a2⟩ := shown_ok r hr
  have a1' := (Rat.cast_le (K := ℝ)).2 a1; have a2' := (Rat.cast_le (K := ℝ)).2 a2
  have f0' := (Rat.cast_le (K := ℝ)).2 f0; have f2' := (Rat.cast_le (K := ℝ)).2 f2; have f4' := (Rat.cast_le (K := ℝ)).2 f4
  push_cast at a1' a2' f0' f2' f4'
  have o := over_le hr t C ho ht; have d := old_le (n := n) (f := f) hr t C hQ
  have φ : 1 ≤ flip (r.row t) w ∧ flip (r.row t) w ≤ 16 := by
    cases w
    · exact ⟨le_rfl, by show (1 : ℝ) ≤ 16; norm_num⟩
    · exact ⟨(flip_le hr t).1, (flip_le hr t).2.trans ((rpow_le_rpow_of_exponent_le one_le_two f4').trans (by norm_num))⟩
  have s : 0 ≤ stopTerm (r.sharing t C) ∧ stopTerm (r.sharing t C) ≤ 1 / 2 ^ 250 :=
    ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (by norm_num),
      (div_le_div_of_nonneg_right (attempts_le hr t C) (by norm_num)).trans (by norm_num)⟩
  exact gather (div_nonneg zero_le_one (pow_nonneg zero_le_two _)) (half_pow_le (by norm_num)) (good_le hr t C) (draw_le t C h) (side_le hr)
    (add_nonneg o.1 d.1) ((add_le_add o.2 d.2).trans (by norm_num)) (hk r hr t C n f) (end_le hr t C) k0 t0 s.1 s.2 φ.1 φ.2 a1'
    (sub_le_self _ a2') f0' f2'
omit hr

theorem figures_of (hu : Unforgeable) (hf : RowsFit) (ho : Offers) (ht : Top) (hk : Costs) : Figures := by
  intro r hr t hs C n f h D hD w 𝒜 q k hc hQ hn
  have k0 : 0 ≤ keyTerm D w (front D 𝒜) := by unfold keyTerm; split_ifs <;> exact abs_nonneg _
  refine (hu _ _ _ (hf r hr t hs C n f) D hD w 𝒜 q k hc).trans
    ((add_le_add (front_le hr t C hQ hn) (core_le hr t C ho ht hk h w hQ k0 ENNReal.toReal_nonneg)).trans_eq ?_)
  rw [← add_assoc]; congr 1; norm_num
end RimeCapped.Any.Rows
