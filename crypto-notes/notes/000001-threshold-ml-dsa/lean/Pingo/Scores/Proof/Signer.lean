import Pingo.Scores.Statement.Nonce
import Pingo.Scores.Proof.Rounding
import Pingo.Scores.Proof.Product
import JointTest.Proof.NonceLaw

/-! # One signer -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Real Finset Classical Glaze JointTest JointTest.Proof
open Pingo.Coin
open Common hiding Vec
open scoped ENNReal Matrix
variable {d m : ℕ} {W : Type} [Finite W] {I : Images d W} {η e : ℝ} {P : Party d m} {μ : Measure (Vec (m + 1))}

section
variable (hn : (noise P).PosDef) (h : I.Smooth (noise P) η) (h1 : η < 1)
include hn h h1

theorem measurable_both (y : Fin d → ℤ) (n : ℤ) : Measurable fun g => nonceLaw I P g y * scoreLaw (P.padded g) n :=
  (measurable_nonceLaw hn h h1 y).mul ((measurable_scoreLaw n).comp (measurable_padded P))

theorem measurable_signer (x : (Fin d → ℤ) × ℤ) :
    Measurable fun g => (do pure (← nonceLaw I P g, ← scoreLaw (P.padded g)) : PMF _) x := by
  have e : ∀ g, (do pure (← nonceLaw I P g, ← scoreLaw (P.padded g)) : PMF _) x =
    nonceLaw I P g x.1 * scoreLaw (P.padded g) x.2 := fun g => pair_apply _ (fun _ => _) _ _
  simp only [e]; exact measurable_both hn h h1 _ _

theorem signer_apply [IsProbabilityMeasure μ] (y : Fin d → ℤ) (n : ℤ) :
    signer I P μ (y, n) = ∫⁻ g, nonceLaw I P g y * scoreLaw (P.padded g) n ∂μ := by
  rw [signer, mix_apply _ (measurable_signer hn h h1)]
  exact lintegral_congr fun g => pair_apply _ (fun _ => _) _ _

theorem tsum_signer [IsProbabilityMeasure μ] (y : Fin d → ℤ) (φ : ℤ → ℝ≥0∞) :
    ∑' n, signer I P μ (y, n) * φ n = ∫⁻ g, nonceLaw I P g y * mean (scoreLaw (P.padded g)) φ ∂μ := by
  simp only [signer_apply hn h h1, mean, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [lintegral_tsum fun n => ((measurable_both hn h h1 y n).mul_const _).aemeasurable]
  exact tsum_congr fun n => (lintegral_mul_const _ (measurable_both hn h h1 y n)).symm

theorem map_fst_signer [IsProbabilityMeasure μ] : (signer I P μ).map Prod.fst = drawn I P μ := by
  ext y
  have := tsum_signer (μ := μ) hn h h1 y fun _ => 1
  simp only [mul_one, mean_const] at this
  rw [map_fst_apply, this, drawn, mix_apply _ (measurable_nonceLaw hn h h1)]

theorem signer_zero [IsProbabilityMeasure μ] {y : Fin d → ℤ} (hy : I.image y ∉ I.good) (n : ℤ) : signer I P μ (y, n) = 0 := by
  simp only [signer_apply hn h h1, nonceLaw_zero hn h h1 _ hy, zero_mul, lintegral_zero]

theorem signer_le (b : Bounded e μ) : RatioLe (.ofReal e) (signer I P μ) (signer I P (stdGaussian _)) :=
  haveI := b.1
  mix_le b.2 (measurable_signer hn h h1)

theorem image_score_le (hk : ‖P.kc‖ ≤ P.len) (w : W) (n : ℤ) :
    (∑' y, if I.image y = w then signer I P (stdGaussian _) (y, n) else 0) ≤
      .ofReal (smoothFactor η / #I.good) * pi1 P.len n := by
  have e : ∀ y, (if I.image y = w then signer I P (stdGaussian _) (y, n) else 0) =
      ∫⁻ g, (if w = I.image y then nonceLaw I P g y else 0) * scoreLaw (P.padded g) n ∂stdGaussian _ := fun y => by
    by_cases c : I.image y = w
    · simp only [if_pos c, if_pos c.symm, signer_apply hn h h1]
    · simp only [if_neg c, if_neg (Ne.symm c), zero_mul, lintegral_zero]
  simp only [e]
  rw [← lintegral_tsum fun y => ?_, pi1_eq P hk, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  · refine lintegral_mono fun g => ?_
    rw [ENNReal.tsum_mul_right, ← PMF.map_apply]
    exact mul_le_mul_left (image_le hn h h1 g w) _
  · split_ifs
    exacts [(measurable_both hn h h1 y n).aemeasurable, by simp only [zero_mul]; exact aemeasurable_const]
end

omit [Finite W] in
theorem bounded_nonneg (b : Bounded e μ) : 1 ≤ e := by
  haveI := b.1
  simpa using b.2 Set.univ

theorem image_signer_le (h1 : η < 1) (h : Honest I η P) (b : Bounded e μ) (w : W) (n : ℤ) :
    (∑' y, if I.image y = w then signer I P μ (y, n) else 0) ≤
      .ofReal (e * smoothFactor η) * evenMass I w * pi1 P.len n := by
  haveI := b.1
  rw [evenMass]
  split_ifs with hw
  swap
  · refine (ENNReal.tsum_eq_zero.2 fun y => ?_).trans_le zero_le
    split_ifs with c
    exacts [signer_zero h.2.1 h.2.2 h1 (c ▸ hw) n, rfl]
  rw [← div_eq_mul_inv, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 h.2.2.2.1.card_pos), mul_div_assoc,
    ENNReal.ofReal_mul (zero_le_one.trans (bounded_nonneg b)), mul_assoc]
  refine le_trans ?_ (mul_le_mul_right (image_score_le h.2.1 h.2.2 h1 h.1.2.2.1 w n) _)
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun y => ?_
  split_ifs
  exacts [signer_le h.2.1 h.2.2 h1 b _, zero_le]

theorem oneSigner : OneSigner := fun _ _ _ _ _ _ _ _ _ h1 h b =>
  ⟨signer_le h.2.1 h.2.2 h1 b, fun w n => (map_left_apply _ _ w n).trans_le (image_signer_le h1 h b w n)⟩

theorem tilted_mem (h1 : η < 1) (h : Honest I η P) {y : Fin d → ℤ} (hy : I.image y ∈ I.good) :
    .ofReal (tilted I P y / (1 + η)) ≤ ∑' n : ℤ, signer I P (stdGaussian _) (y, n) * .ofReal (exp (delta * n)) ∧
      ∑' n : ℤ, signer I P (stdGaussian _) (y, n) * .ofReal (exp (delta * n)) ≤ .ofReal (tilted I P y / (1 - η)) := by
  obtain ⟨ok, hn, h⟩ := h
  have a := lintegral_nonceLaw_mem hn h h1 (stdGaussian _) (fun g => .ofReal (exp (1 * P.padded g))) hy
  have := smooth_nonneg h h1
  have s := size_pos h h.2.1
  have e : ∀ b : ℝ, 0 < b → ENNReal.ofReal (tilted I P y / b) = .ofReal (b * (I.share * #I.good))⁻¹ *
      .ofReal (normal P.cov ((fun i => (y i : ℝ)) + P.shift.ofLp)) := fun b hb => by
    rw [← ENNReal.ofReal_mul (by positivity), tilted, div_div, mul_comm b, div_eq_inv_mul]; rfl
  simp only [lintegral_exp_padded P ok hn] at a
  simp only [one_pow, sub_self, zero_mul, zero_div, exp_zero, one_mul, one_smul] at a
  rw [tsum_signer hn h h1, e _ (by linarith), e _ (by linarith)]
  simpa only [mean_score] using a

theorem tiltedNonce : TiltedNonce := fun _ _ _ _ _ _ _ h1 h _ hy => tilted_mem h1 h hy

theorem bind_given_fst {α β : Type} (p : PMF (α × β)) :
    ((p.map Prod.fst).bind fun a => ((given p fun x => x.1 = a).map Prod.snd).map fun b => (a, b)) = p := by
  ext ⟨a, b⟩
  refine (pair_apply _ (fun a => (given p fun x => x.1 = a).map Prod.snd) a b).trans ?_
  have ev : p.toOuterMeasure {x | x.1 = a} = p.map Prod.fst a := by
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
  by_cases z : p.map Prod.fst a = 0
  · rw [z, zero_mul]
    exact (ENNReal.tsum_eq_zero.1 ((map_fst_apply p a).symm.trans z) b).symm
  · rw [PMF.map_apply Prod.snd, tsum_eq_single (a, b) fun x hx => ?_, if_pos rfl, given_apply (ev ▸ z), if_pos rfl, ev, mul_comm,
      mul_assoc, ENNReal.inv_mul_cancel z (PMF.apply_ne_top _ _), mul_one]
    split_ifs with c
    · rw [given_apply (ev ▸ z), if_neg fun c' => hx (Prod.ext c' c.symm), zero_mul]
    · rfl

theorem lazy : Lazy := fun _ _ _ _ I _ P c μ _ h1 hn h =>
  ⟨(map_fst_signer (P := atChallenge P c) (μ := μ) hn h h1 : _ = drawn I P μ) ▸ bind_given_fst _, signer_apply hn h h1⟩

end Pingo.Scores.Proof
