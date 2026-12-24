import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
import Glaze.Game.Proof.Fixed.DirectionShrink
import Ml87.Glaze.Common.Tools.Given
-- A copy of `Glaze.Centred.Game.Proof.Fixed.DirectionWords` at the constants of ML-DSA-87.
/-! # The words of the direction as cells of a normal vector -/
noncomputable section
namespace Glaze.Game.Fixed.Dir
open Common hiding Vec
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

theorem inv_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.000001) : (ENNReal.ofReal (1 - x))⁻¹ ≤ .ofReal (exp (1.00001 * x)) := by
  have p : 0 < 1 - x := by linarith
  rw [← ENNReal.ofReal_inv_of_pos p]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _))
  rw [inv_le_iff_one_le_mul₀ p]
  nlinarith [mul_le_mul_of_nonneg_left h1 h0]
theorem pass_ge {β : Type} (p : PMF β) {test : β → Prop} {x : ℝ} (h0 : 0 ≤ x) (h : p.toOuterMeasure {b | ¬ test b} ≤ .ofReal x) :
    .ofReal (1 - x) ≤ p.toOuterMeasure {b | test b} := by
  rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one, tsub_le_iff_right, ← event_compl p {b | test b}]
  exact add_le_add_right h _

theorem unkept : (Common.unif (Word 192)).toOuterMeasure {x | ¬ x.Kept} ≤ .ofReal (2⁻¹ ^ 95) := by
  have c : {x : Word 192 | ¬ x.Kept}.encard ≤ (2 * 2 ^ 96 : ℕ) := by
    have := encard_le_encard_of_injOn (s := {x : Word 192 | ¬ x.Kept}) (t := Iio 2 ×ˢ Iio (2 ^ 96))
      (f := fun x => (x.val / 2 ^ 191, x.val % 2 ^ 191)) (fun x hx => ⟨by
        have := x.isLt; show x.val / 2 ^ 191 < 2; omega, not_le.1 hx⟩) fun x _ y _ h => Fin.ext (by
        have := Prod.ext_iff.1 h; dsimp only at this; omega)
    rwa [encard_prod, ← Finset.coe_range, ← Finset.coe_range, encard_coe_eq_coe_finsetCard, encard_coe_eq_coe_finsetCard,
      Finset.card_range, Finset.card_range, ← Nat.cast_mul] at this
  have := mean_unif_set _ _ c
  rw [mean_ind, Fintype.card_fin] at this
  refine this.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos (by positivity)]
  norm_num

theorem kept_of_mem {z} (h : z ∈ words.support) (t) : (z t).Kept := by
  have : normalWord (z t) ≠ 0 := by
    rw [PMF.mem_support_iff, words, each_apply] at h
    exact Finset.prod_ne_zero_iff.1 h t (Finset.mem_univ _)
  refine given_passes (fun c => ?_) this
  have := pass_ge _ (by positivity) unkept
  rw [c, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
  norm_num at this
theorem words_le (z) : words z ≤ .ofReal (exp (257.01 * 2⁻¹ ^ 95)) * (2⁻¹ ^ 192) ^ 257 := by
  have one (x) : normalWord x ≤ .ofReal (exp (1.00001 * 2⁻¹ ^ 95)) * 2⁻¹ ^ 192 := by
    have := ((ratioLe_given_of_le (pass_ge _ (by positivity) unkept)).mono (inv_le_exp (by positivity) (by norm_num))) x
    rwa [unif_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, ENNReal.inv_pow] at this
  rw [words, each_apply]
  refine (Finset.prod_le_pow_card _ _ _ fun t _ => one _).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, mul_pow, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) _
  norm_num

def wordsOf (W : ℝ → Word 192) (x : Vec 257) (t : Fin 257) : Word 192 := W (x t)
variable {W : ℝ → Word 192}
theorem measurable_wordsOf (m : Measurable W) : Measurable (wordsOf W) := by
  unfold wordsOf; fun_prop
theorem cell_mass (m : Measurable W) (h : ∀ x, gaussianReal 0 1 (W ⁻¹' {x}) = 2⁻¹ ^ 192) (z) :
    stdGaussian (Vec 257) (wordsOf W ⁻¹' {z}) = (2⁻¹ ^ 192) ^ 257 := by
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop) (measurable_wordsOf m (measurableSet_singleton z))]
  have : WithLp.toLp 2 ⁻¹' (wordsOf W ⁻¹' {z}) = univ.pi fun t => W ⁻¹' {z t} := by
    ext x; simp [funext_iff, wordsOf]
  rw [this, Measure.pi_pi]
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

variable (hW : ∀ z, (W z).Kept → |normalAt (W z) - z| ≤ 2⁻¹ ^ 98 ∧ |z| ≤ 11.3) {x : Vec 257}
include hW
theorem near_of_kept (h : ∀ t, (wordsOf W x t).Kept) : ‖x - normals (wordsOf W x)‖ ≤ 17 * 2⁻¹ ^ 98 ∧ ‖x‖ ≤ 182 := by
  have a := norm_sq_le (v := x - normals (wordsOf W x)) fun t => by rw [PiLp.sub_apply, abs_sub_comm]; exact (hW _ (h t)).1
  have b := norm_sq_le (v := x) fun t => (hW _ (h t)).2
  exact ⟨le_of_abs_le (abs_le_of_sq_le_sq (a.trans (by norm_num)) (by positivity)),
    le_of_abs_le (abs_le_of_sq_le_sq (b.trans (by norm_num)) (by positivity))⟩
theorem near_of_long (h : Long (wordsOf W x)) : x ≠ 0 ∧ ‖dirn x - directionAt (wordsOf W x)‖ ≤ 2⁻¹ ^ 95 := by
  have a := (near_of_kept hW h.1).1
  have l := h.2
  have n : normals (wordsOf W x) ≠ 0 := norm_pos_iff.1 (by linarith)
  have x0 : x ≠ 0 := by
    rintro rfl
    rw [zero_sub, norm_neg] at a
    linarith
  refine ⟨x0, (dirn_sub x0 n).trans ?_⟩
  rw [div_le_iff₀ (by linarith)]
  linarith
theorem short_of_kept (h : ∀ t, (wordsOf W x t).Kept) (s : ¬ Long (wordsOf W x)) : ‖x‖ < 6.0001 := by
  have a := (near_of_kept hW h).1
  have l : ‖normals (wordsOf W x)‖ < 6 := not_le.1 fun c => s ⟨h, c⟩
  linarith [norm_sub_norm_le x (normals (wordsOf W x))]

end Glaze.Game.Fixed.Dir
