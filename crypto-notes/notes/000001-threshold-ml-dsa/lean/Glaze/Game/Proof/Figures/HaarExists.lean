import Glaze.Game.Statement.Figures
import Glaze.Witness.Haar
import JointTest.Proof.NonceMix
/-! # A rotation that is near Haar

The word is the matrix of a Haar rotation, rounded at 40 bits. The exact rotation of a word is any rotation with this rounding. -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory Real Finset Classical JointTest Glaze.Witness
open scoped ENNReal RealInnerProductSpace

/-- The rounded matrix of a rotation. -/
def wordOf (A : Rot 257) (i j : Fin 257) : ℤ := round (2 ^ 40 * A.1 (EuclideanSpace.single j 1) i)
/-- The rounded Haar rotation. -/
def roundedHaar : Rotation := ⟨Fin 257 → Fin 257 → ℤ, mix (haarRot 257) fun A => pure (wordOf A),
  fun ω => if h : ∃ A, wordOf A = ω then Unitary.linearIsometryEquiv h.choose else .refl ℝ _, id⟩

theorem measurable_wordOf : Measurable wordOf := by
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  have c : Continuous fun A : Rot 257 => 2 ^ 40 * A.1 (EuclideanSpace.single j 1) i + 1 / 2 := by fun_prop
  simpa only [wordOf, round_eq] using c.measurable.floor

/-- The rounding moves no vector by more than `257 · 2⁻⁴¹` times its length. -/
theorem wordOf_near (A : Rot 257) (y : Vec 257) : ‖roundedHaar.mean (wordOf A) y - A.1 y‖ ≤ 257 / 2 ^ 41 * ‖y‖ := by
  have e (i : Fin 257) : (roundedHaar.mean (wordOf A) y - A.1 y) i =
      ∑ j, ((wordOf A i j : ℝ) / 2 ^ 40 - A.1 (EuclideanSpace.single j 1) i) * y j := by
    have : A.1 y i = ∑ j, A.1 (EuclideanSpace.single j 1) i * y j := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 257) ℝ).sum_repr y]
      simp [mul_comm]
    rw [PiLp.sub_apply, this]
    simp only [sub_mul, sum_sub_distrib]; rfl
  have d (i j : Fin 257) : ((wordOf A i j : ℝ) / 2 ^ 40 - A.1 (EuclideanSpace.single j 1) i) ^ 2 ≤ (1 / 2 ^ 41) ^ 2 := by
    have := abs_le.1 (abs_sub_round (2 ^ 40 * A.1 (EuclideanSpace.single j 1) i))
    exact sq_le_sq' (by rw [wordOf]; linarith [this.2]) (by rw [wordOf]; linarith [this.1])
  refine le_of_sq_le_sq_of_nonneg ?_ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
  calc _ ≤ ∑ _i : Fin 257, (∑ _j : Fin 257, (1 / 2 ^ 41 : ℝ) ^ 2) * ∑ j, y j ^ 2 := sum_le_sum fun i _ => by
        rw [e]
        exact (sum_mul_sq_le_sq_mul_sq ..).trans (mul_le_mul_of_nonneg_right (sum_le_sum fun j _ => d i j) (by positivity))
    _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
where le_of_sq_le_sq_of_nonneg {a b : ℝ} (h : a ^ 2 ≤ b ^ 2) (hb : 0 ≤ b) : a ≤ b := (abs_le_of_sq_le_sq' h hb).2

theorem law_apply (S : Set (Fin 257 → Fin 257 → ℤ)) : roundedHaar.law.toOuterMeasure S = haarRot 257 (wordOf ⁻¹' S) := by
  have m : MeasurableSet (wordOf ⁻¹' S) := measurable_wordOf (Set.to_countable (α := Fin 257 → Fin 257 → ℤ) S).measurableSet
  refine (mean_ind _ (· ∈ S)).symm.trans ((Proof.mean_mix (haarRot 257) (Proof.measurable_pure measurable_wordOf) _).trans ?_)
  rw [← lintegral_indicator_one m]
  refine lintegral_congr fun A => ?_
  refine (mean_pure' _ _).trans ?_
  by_cases h : wordOf A ∈ S <;> simp [ind, h]

theorem rpow_ge : (2 : ℝ)⁻¹ ^ 17 ≤ 2 ^ (-16.2 : ℝ) := by
  rw [inv_pow, ← rpow_natCast, ← rpow_neg zero_le_two]
  exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

theorem roundedHaar_near : roundedHaar.NearHaar := by
  refine ⟨fun ω h y => ?_, ?_, fun k a hk ha x => ?_⟩
  · obtain ⟨A, rfl⟩ : ∃ A, wordOf A = ω := by
      by_contra c
      exact h ((PMF.toOuterMeasure_apply_singleton ..).symm.trans ((law_apply _).trans
        (measure_mono_null (fun A e => c ⟨A, e⟩) measure_empty)))
    have := norm_sub_norm_le (roundedHaar.mean (wordOf A) y) (A.1 y)
    rw [Unitary.norm_map] at this
    linarith [wordOf_near A y, norm_nonneg y]
  · refine ((law_apply _).trans (measure_mono_null (fun A hA => ?_) measure_empty)).trans_le zero_le
    obtain ⟨y, hy⟩ := hA
    have h : ∃ B, wordOf B = wordOf A := ⟨A, rfl⟩
    have e : roundedHaar.exact (wordOf A) y = h.choose.1 y := congrArg (fun O : Vec 257 ≃ₗᵢ[ℝ] Vec 257 => O y) (dif_pos h)
    have := wordOf_near h.choose y
    rw [h.choose_spec, ← e] at this
    exact hy.not_ge (this.trans (mul_le_mul_of_nonneg_right (le_trans (by norm_num) rpow_ge) (norm_nonneg y)))
  · have f := forcedDirection 257 _ _ _ (haar_exists 257).2.1 (haar_exists 257).2.2 a ha
    have g := sphereLaw_map_inner 256 (-k) 1 (by rw [norm_neg, hk]) zero_le_one
    have m : Measurable fun A : Rot 257 => Unitary.linearIsometryEquiv A a := (haar_exists 257).2.2.comp measurable_prodMk_right
    refine (law_apply _).trans_le ?_
    rw [← g, ← f, Measure.map_map (by fun_prop) m, Measure.map_apply (Measurable.comp (by fun_prop) m) measurableSet_Ici]
    refine le_add_right (le_trans (measure_mono fun A hA => ?_) (le_mul_of_one_le_left' le_self_add))
    have hA : x ≤ ⟪k, roundedHaar.mean (wordOf A) a⟫ := hA
    have := (real_inner_le_norm k _).trans (mul_le_mul_of_nonneg_left (wordOf_near A a) (norm_nonneg k))
    rw [inner_sub_right, hk, ha] at this
    show x - 2.1 / 10 ^ 5 ≤ -⟪-k, A.1 a⟫
    rw [inner_neg_left, neg_neg]
    linarith

/-- **The premise on the rotation can be met.** -/
theorem haarExists : HaarExists := ⟨roundedHaar, roundedHaar_near⟩

end Glaze.Game.Qty
