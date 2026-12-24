import Flurry.Witness.FairClaims
/-! # The honest run in a setting that meets the premises: proofs -/
noncomputable section
open Common
namespace Flurry.Wit
open Classical Finset Function
open scoped ENNReal

theorem outside_le {s1 s2 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (b1 b2 : ℕ) :
    (gauss₂ s1 s2).toOuterMeasure {x | ¬ InBox b1 b2 x} ≤
      .ofReal (2560 * Real.exp (-((b1 : ℝ) + 1) ^ 2 / (2 * s1 ^ 2))) + .ofReal (3072 * Real.exp (-((b2 : ℝ) + 1) ^ 2 / (2 * s2 ^ 2))) := by
  rw [← mean_ind]
  refine (mean_ind_mono _ fun x _ hx => ?_).trans (Gauss.size_tail₂ h1 h2 b1 b2)
  simp only [InBox, not_and_or, not_le] at hx
  exact hx
theorem e_pow (k : ℕ) : (2.7 : ℝ) ^ k ≤ Real.exp k := by
  rw [← Real.exp_one_pow]; exact pow_le_pow_left₀ (by norm_num) (Real.exp_one_gt_d9.le.trans' (by norm_num)) k
theorem exp_neg_le {x : ℝ} (k : ℕ) (h : (k : ℝ) ≤ x) : Real.exp (-x) ≤ 1 / 2.7 ^ k := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by positivity) ((e_pow k).trans (Real.exp_le_exp.2 h))
theorem piece_tail : 2560 * Real.exp (-((1000 : ℕ) + 1 : ℝ) ^ 2 / (2 * 64 ^ 2)) + 3072 * Real.exp (-((150 : ℕ) + 1 : ℝ) ^ 2 / (2 * 13 ^ 2)) ≤ 1 / 2 ^ 80 := by
  have a := exp_neg_le (x := ((1000 : ℕ) + 1 : ℝ) ^ 2 / (2 * 64 ^ 2)) 122 (by norm_num)
  have b := exp_neg_le (x := ((150 : ℕ) + 1 : ℝ) ^ 2 / (2 * 13 ^ 2)) 67 (by norm_num)
  rw [neg_div] at *
  nlinarith [a, b]
theorem nonce_tail : 2560 * Real.exp (-((200000 : ℕ) + 1 : ℝ) ^ 2 / (2 * 16000 ^ 2)) + 3072 * Real.exp (-((20000 : ℕ) + 1 : ℝ) ^ 2 / (2 * 1700 ^ 2)) ≤ 1 / 2 ^ 80 := by
  have a := exp_neg_le (x := ((200000 : ℕ) + 1 : ℝ) ^ 2 / (2 * 16000 ^ 2)) 78 (by norm_num)
  have b := exp_neg_le (x := ((20000 : ℕ) + 1 : ℝ) ^ 2 / (2 * 1700 ^ 2)) 69 (by norm_num)
  rw [neg_div] at *
  nlinarith [a, b]

theorem inside_ge {s1 s2 : ℝ} {b1 b2 : ℕ} (h : (gauss₂ s1 s2).toOuterMeasure {x | ¬ InBox b1 b2 x} ≤ .ofReal (1 / 2 ^ 80)) :
    ENNReal.ofReal (1 - 1 / 2 ^ 80) ≤ (gauss₂ s1 s2).toOuterMeasure {x | InBox b1 b2 x} := by
  have e := event_compl (gauss₂ s1 s2) {x | InBox b1 b2 x}
  have c : ({x | InBox b1 b2 x}ᶜ : Set Pair) = {x | ¬ InBox b1 b2 x} := rfl
  rw [c] at e
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one]
  calc 1 - ENNReal.ofReal (1 / 2 ^ 80) ≤ 1 - (gauss₂ s1 s2).toOuterMeasure {x | ¬ InBox b1 b2 x} := tsub_le_tsub_left h _
    _ = _ := by rw [← e, ENNReal.add_sub_cancel_right (event_ne_top _ _)]
theorem cut_le {s1 s2 : ℝ} {b1 b2 : ℕ} (h : (gauss₂ s1 s2).toOuterMeasure {x | ¬ InBox b1 b2 x} ≤ .ofReal (1 / 2 ^ 80)) (x : Pair) :
    cut s1 s2 b1 b2 x ≤ .ofReal (1 + 1 / 2 ^ 77) * gauss₂ s1 s2 x := by
  refine ((ratioLe_given_of_le (inside_ge h)) x).trans ?_
  gcongr
  rw [← ENNReal.ofReal_inv_of_pos (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem cut_short {s1 s2 : ℝ} {b1 b2 : ℕ} (h : (gauss₂ s1 s2).toOuterMeasure {x | ¬ InBox b1 b2 x} ≤ .ofReal (1 / 2 ^ 80)) :
    Short (cut s1 s2 b1 b2) b1 b2 := fun x hx =>
  given_passes (ne_of_gt ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le (inside_ge h))) hx
theorem piece_out : (gauss₂ 64 13).toOuterMeasure {x | ¬ InBox 1000 150 x} ≤ .ofReal (1 / 2 ^ 80) :=
  (outside_le (by norm_num) (by norm_num) 1000 150).trans (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal piece_tail)
theorem nonce_out : (gauss₂ 16000 1700).toOuterMeasure {x | ¬ InBox 200000 20000 x} ≤ .ofReal (1 / 2 ^ 80) :=
  (outside_le (by norm_num) (by norm_num) 200000 20000).trans (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; exact ENNReal.ofReal_le_ofReal nonce_tail)
set_option maxRecDepth 100000 in
theorem fair_fit : fair.Fit (1 / 2 ^ 77) := by
  refine ⟨⟨by simp, by norm_num, by norm_num [q]⟩, fun _ => by norm_num, by norm_num, fun x => ?_, fun D x => ?_, by norm_num⟩
  · exact (cut_le piece_out x).trans (by norm_num)
  · rw [Row.wide, Nat.cast_one, Real.sqrt_one, mul_one, mul_one]
    exact (cut_le nonce_out x).trans (by norm_num)
theorem fair_keeps : fair.Keeps 25 6 :=
  by refine ⟨⟨fun _ => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun _ => ?_⟩ <;> simp only [Setting.machine] <;> norm_num
theorem fair_wide : fair.Wide := fun _ => by norm_num
set_option maxRecDepth 100000 in
theorem fairRun : FairRun := by
  refine ⟨fair_fit, fair_keeps, fair_wide, ?_⟩
  exact sure_on fun g => on_odds fun A p rho =>
    on_getD (both_runs (f := fun k sg => (⟨k.r, ⟨rho, A, high k.t⟩, [0], sg⟩ : Forgery _)) (by exact le_rfl) p fun _ _ _ _ ⟨e, b, _, ⟨ct, c, _, a⟩, _, ok⟩ =>
      ⟨⟨ok ⟨le_rfl, rfl, cut_short piece_out, cut_short nonce_out⟩, e, fun _ => rfl⟩, b, ct, c, a⟩)
end Flurry.Wit
