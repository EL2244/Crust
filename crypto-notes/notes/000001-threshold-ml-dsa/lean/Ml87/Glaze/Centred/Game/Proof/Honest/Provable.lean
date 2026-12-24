import Ml87.Glaze.Centred.Game.Proof.Premises.Masses
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
import Ml87.Glaze.Common.Tools.GaussTail
-- A copy of `Glaze.Centred.Game.Proof.Honest.Provable` at the constants of ML-DSA-87.
/-! # An honest proof can hold with a score of moderate size -/
noncomputable section
namespace Glaze.Game.Path
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Prem
open Finset hiding image
open scoped ENNReal
variable {R : Rotation} {ρ : Row} {A : Mat} {x : Pair} {κ : Fin 128 → ℤ} {c : Chal}

/-- The score lies within `2.5 B + B²` nats of zero. -/
def Mild (ρ : Row) (n : ℤ) : Prop := (|n| : ℝ) * unit ≤ 2.5 * ρ.B + ρ.B ^ 2
/-- The real draws at which some such score meets the relation. -/
def fine (ρ : Row) (κ : Fin 128 → ℤ) (w : Twist R) (c : Chal) (j : ZMod 32 × ZMod 32) : Set (Vec 257 × ℝ) :=
  {z | ∃ n : ℤ, Mild ρ n ∧ (entryOf κ j z).Proves ρ w c (radiusOf z) n}
/-- These draws have a positive chance, for some twist and some indices. -/
def Possible (ρ : Row) (R : Rotation) (κ : Fin 128 → ℤ) (c : Chal) : Prop :=
  ∃ w ∈ R.twist.support, ∃ j, source w j (fine ρ κ w c j) ≠ 0

theorem eq_zero_of_mean {α : Type} {p : PMF α} {g : α → ℝ≥0∞} (h : mean p g = 0) {a : α} (ha : a ∈ p.support) : g a = 0 :=
  (mul_eq_zero.1 (ENNReal.tsum_eq_zero.1 h a)).resolve_left ha
theorem mem_dithered (θ : ℝ) (n : ℤ) : n ∈ (dithered θ).support :=
  Gauss.mem_support_gauss (by have := Grid.unit_mem.1; positivity) _ n
theorem mem_nonceLaw {d m : ℕ} {W : Type} [Finite W] {I : Images d W} {P : Glaze.Party d m} (h : Honest I (2⁻¹ ^ 110) P)
    (g : Vec (m + 1)) {y : Fin d → ℤ} (hy : I.image y ∈ I.good) : y ∈ (nonceLaw I P g).support := by
  rw [PMF.mem_support_iff, nonceLaw_apply h.2.1 h.2.2 (by norm_num), if_pos hy]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (div_pos (exp_pos _) (scale_pos h.2.1))).ne'
    (ENNReal.inv_ne_zero.2 (over_ne h.2.2 (by norm_num) h.2.2.2.1 _).2)
theorem measurable_event (j : ZMod 32 × ZMod 32) (P : Entry → ℤ → Prop) :
    Measurable fun z => ind (P (entryOf κ j z) (radiusOf z)) :=
  (measurable_of_countable fun p : (Fin 257 → ℤ) × ℤ => ind (P ⟨κ, p.1, j.1, j.2⟩ p.2)).comp
    ((measurable_direction.comp measurable_fst).prodMk measurable_radiusOf)

/-- Each nonce with a kept image comes with an entry, a radius and a moderate score that meet the relation. -/
theorem mem_drawn (h : Honest (images A) (2⁻¹ ^ 110) (partyAt ρ x κ c)) {w : Twist R} {j : ZMod 32 × ZMod 32}
    (pos : source w j (fine ρ κ w c j) ≠ 0) {y : Pair} (hy : ∀ i, image A y i ≠ -1) :
    ∃ d ∈ (drawn ρ A x κ w c).support, Mild ρ d.2.2.2 ∧ d.1.Proves ρ w c d.2.1 d.2.2.2 ∧ d.2.2.1 = y := by
  obtain ⟨y, rfl⟩ : ∃ y', parts y' = y := (partsEquiv ℤ).surjective y
  by_contra none
  have z := (mean_ind_eq_zero (drawn ρ A x κ w c) _).2 fun d hd e => none ⟨d, hd, e⟩
  rw [mean_drawn h] at z
  have z := eq_zero_of_mean z (PMF.mem_support_uniformOfFintype j)
  rw [lintegral_eq_zero_iff (measurable_mean
    (fun y => (measurable_nonceLaw h.2.1 h.2.2 (by norm_num) y).comp (measurable_latentOf w)) fun y' => measurable_mean
      (fun n => (measurable_dithered_padded _ n).comp (measurable_latentOf w)) fun n =>
        measurable_event j fun e r => Mild ρ n ∧ e.Proves ρ w c r n ∧ parts y' = parts y)] at z
  refine pos (measure_eq_zero_iff_ae_notMem.2 (z.mono fun u e ⟨n, mild, ok⟩ => ?_))
  have := eq_zero_of_mean (eq_zero_of_mean e (mem_nonceLaw h _ (by rw [mem_good]; exact hy))) (mem_dithered _ n)
  rw [ind_pos ⟨mild, ok, rfl⟩] at this
  exact one_ne_zero this

/-! ## From the chance of a failed proof -/
theorem gauss_tail {s : ℝ} (hs : 3 ≤ s) (u : ℝ) : mean (gauss s u) (fun n => ind (2.49 * s ≤ |n - u|)) ≤ .ofReal 0.128 := by
  have d0 := Gauss.delta_nonneg 3
  have d : Gauss.delta 3 ≤ 2⁻¹ ^ 5 := Gauss.delta_three_le.trans <| by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have k : (1 + Gauss.delta 3) / (1 - Gauss.delta 3) ≤ exp 0.1 :=
    le_trans (by rw [div_le_iff₀ (by linarith)]; linarith) (add_one_le_exp 0.1)
  have one (e : ℝ) (he : e ^ 2 = 1) : mean (gauss s u) (fun n => ind (2.49 * s ≤ e * (n - u))) ≤ .ofReal 0.064 := by
    refine (Gauss.chernoff _ (fun n : ℤ => e * (n - u)) (l := 2.5 / s) (K := 0.1 + 3.125) (by positivity) ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · simp only [← mul_assoc]
      refine (Gauss.mgf_le_centre (by norm_num) hs u _).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [exp_add, show (2.5 / s * e) ^ 2 * s ^ 2 / 2 = 3.125 by rw [mul_pow, he]; field_simp; norm_num]
      exact mul_le_mul_of_nonneg_right k (exp_pos _).le
    · rw [show 0.1 + 3.125 - 2.5 / s * (2.49 * s) = -(3 : ℕ) by field_simp; norm_num]
      exact (exp_neg_nat_le 3).trans (by norm_num)
  refine le_trans ?_ ((add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))).trans_eq ?_)
  · refine le_trans (mean_ind_mono _ fun n _ h => ?_) (mean_ind_or_le ..)
    simpa only [one_mul, neg_one_mul] using le_abs.1 h
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
theorem shells_le : shells ≤ (2 : ℝ≥0∞) • chiLaw 257 := Measure.le_iff'.2 fun s => by
  rw [shells_eq, Measure.add_apply, Measure.smul_apply, smul_eq_mul, two_mul]
  refine add_le_add (inner_le s) ((extra_le s).trans (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)))
  exact rpow_le_one_of_one_le_of_nonpos one_le_two (by norm_num)
/-- The score is seldom large. -/
theorem wild_le (h : ρ ∈ rows) {P : Glaze.Party (15 * 256) 256} (hP : ‖P.kc‖ ≤ P.len) (hB : P.len = ρ.B) :
    ∫⁻ g, mean (dithered (P.padded g)) (fun n => ind ¬ Mild ρ n) ∂spherical shells ≤ .ofReal 0.4 := by
  have := shells_prob
  have u := Grid.unit_mem
  have B := (rowFacts h).B
  have m : Measurable fun θ => mean (dithered θ) fun n => ind ¬ Mild ρ n := measurable_mean measurable_dithered fun _ => measurable_const
  have s : s2 ≤ 2⁻¹ ^ 27 := by unfold s2; nlinarith [pow_le_pow_left₀ u.1.le u.2 2]
  have r := Grid.r2_le
  have r0 := Grid.r2_pos
  have V : 9 * unit ^ 2 ≤ s2 + ρ.B ^ 2 := Grid.nine_le (by nlinarith)
  have k : (1 + 2⁻¹ ^ 200 : ℝ≥0∞) ≤ .ofReal 1.2 := Grid.factor_eq.trans_le (ENNReal.ofReal_le_ofReal (by norm_num))
  have mass (n : ℤ) : freeMass ρ.B (chiLaw 257) n ≤ .ofReal 1.2 * .ofReal 1.2 *
      gauss (√(s2 + ρ.B ^ 2) / unit) ((0 + -ρ.B ^ 2 / 2 - r2 / 2) / unit) n := by
    have a := (lintegral_dithered_within 0 (-ρ.B ^ 2 / 2) (sq_nonneg ρ.B) n).1
    simp only [zero_add (_ : ℝ)] at a ⊢
    rw [freeMass_chi, mul_assoc]
    exact a.trans (mul_le_mul' k ((Grid.gauss_within _ V n).2.trans (mul_le_mul_left k _)))
  calc _ ≤ ∫⁻ g, mean (dithered (P.padded g)) (fun n => ind ¬ Mild ρ n) ∂(2 : ℝ≥0∞) • spherical (chiLaw 257) :=
        lintegral_mono' (spherical_le shells_le) le_rfl
    _ = 2 * ∑' n, freeMass ρ.B (chiLaw 257) n * ind ¬ Mild ρ n := by
        rw [lintegral_smul_measure, smul_eq_mul, lintegral_padded_spherical P hP _ m, hB]
        simp only [mean, freeMass, ← lintegral_mul_const' _ _ (ind_ne_top _)]
        exact congrArg _ (lintegral_tsum fun n => (((measurable_dithered n).comp (by fun_prop)).mul_const _).aemeasurable)
    _ ≤ 2 * (.ofReal 1.2 * .ofReal 1.2 * .ofReal 0.128) := by
        refine mul_le_mul_right (le_trans ?_
          (mul_le_mul_right (gauss_tail (Grid.three_le V) ((0 + -ρ.B ^ 2 / 2 - r2 / 2) / unit)) _)) _
        rw [mean, ← ENNReal.tsum_mul_left]
        refine ENNReal.tsum_le_tsum fun n => le_trans (mul_le_mul' (mass n) (ind_mono fun w => ?_)) (mul_assoc ..).le
        have w : 2.5 * ρ.B + ρ.B ^ 2 < |(n : ℝ)| * unit := not_le.1 w
        have q : √(s2 + ρ.B ^ 2) ≤ 1.004 * ρ.B := sqrt_le_iff.2 ⟨by linarith [B.1], by nlinarith [B.1]⟩
        have t := abs_sub_abs_le_abs_sub ((n : ℝ) * unit) (0 + -ρ.B ^ 2 / 2 - r2 / 2)
        rw [abs_mul, abs_of_pos u.1, abs_of_neg (a := 0 + -ρ.B ^ 2 / 2 - r2 / 2) (by nlinarith)] at t
        rw [← mul_div_assoc, div_le_iff₀ u.1, ← abs_of_pos u.1, ← abs_mul, abs_of_pos u.1, sub_mul, div_mul_cancel₀ _ u.1.ne']
        nlinarith [B.1]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
/-- If an honest proof fails with a chance of at most one half, it can hold with a moderate score. -/
theorem possible_of_fail (h : ρ ∈ rows) (hk : ‖(partyAt ρ x κ c).kc‖ ≤ ρ.B) (f : failure ρ R κ c True ≤ .ofReal (1 / 2)) :
    Possible ρ R κ c := by
  by_contra none
  have m : Measurable fun g => mean (dithered ((partyAt ρ 0 κ c).padded g)) fun n => ind ¬ Mild ρ n :=
    measurable_mean (measurable_dithered_padded _) fun _ => measurable_const
  have one (w : Twist R) (hw : w ∈ R.twist.support) : 1 ≤ failGiven ρ κ w c + .ofReal 0.4 := by
    refine le_trans ?_ (add_le_add_right (wild_le h (P := partyAt ρ 0 κ c) hk rfl) _)
    rw [← mean_source w m, failGiven, ← mean_add]
    refine le_mean _ fun j _ => ?_
    have := within_prob (shell_lt (j.1 + w.shift) (j.2 + w.shift'))
    have : IsProbabilityMeasure (source w j) := by unfold source; infer_instance
    refine le_trans ?_ (lintegral_add_right _ (m.comp (measurable_latentOf w))).le
    refine (lintegral_one.trans measure_univ).ge.trans <| lintegral_mono_ae ((measure_eq_zero_iff_ae_notMem.1 (not_not.1 fun p => none ⟨w, hw, j, p⟩)).mono fun z hz => ?_)
    rw [Function.comp_apply, ← mean_add]
    exact le_mean _ fun n _ => (ind_pos (by by_contra e; exact hz ⟨n, by tauto⟩)).ge.trans (ind_or_le ..)
  have := (le_mean _ one).trans_eq (mean_add_const ..)
  rw [← failure_eq] at this
  have := this.trans (add_le_add_left f _)
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.one_le_ofReal] at this
  norm_num at this

end Glaze.Game.Path
