import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
open Common.Hop
noncomputable section
namespace Moulin.Proof.Chain.Move
open Classical Finset Function Common MeasureTheory
open scoped ENNReal
variable {Z ι κ : Type} {V : Z → Type}

section
variable [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)]
theorem measurable_points (e : ι → Z) (φ : (i : ι) → V (e i) → ℝ≥0∞) (t : Finset ι) :
    Measurable fun g : (z : Z) → V z => ∏ i ∈ t, φ i (g (e i)) :=
  t.measurable_fun_prod fun i _ => (Measurable.of_discrete (f := φ i)).comp (measurable_pi_apply (e i))
theorem lintegral_points [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {e : ι → Z} (he : Injective e)
    (φ : (i : ι) → V (e i) → ℝ≥0∞) (t : Finset ι) :
    ∫⁻ g, ∏ i ∈ t, φ i (g (e i)) ∂whole ν = ∏ i ∈ t, avg (ν (e i)) (φ i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    simp only [prod_insert hj]
    rw [lintegral_redraw ν (e j) (fun v g => φ j v * ∏ i ∈ t, φ i (g (e i)))
      fun v => (measurable_points e φ t).const_mul _, ← ih, avg, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun v => ?_
    rw [mul_assoc, ← lintegral_const_mul _ (measurable_points e φ t)]
    refine congrArg _ (lintegral_congr fun g => congrArg _ (prod_congr rfl fun i hi => ?_))
    rw [update_of_ne fun x : e i = e j => hj (he x ▸ hi)]
end
theorem lintegral_power {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞}
    (hf : Measurable f) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : ∫⁻ x, f x ^ θ ∂μ ≤ (∫⁻ x, f x ∂μ) ^ θ := by
  have := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.inv_one_sub_inv h0 h1) (f := fun x => f x ^ θ)
    (g := fun _ => 1) (hf.pow_const θ).aemeasurable aemeasurable_const
  simpa [ENNReal.rpow_rpow_inv h0.ne'] using this
theorem lazy_power [∀ z, Countable (V z)] [Fintype ι] (ν : (z : Z) → PMF (V z)) (p p' : Prog Z V Bool) (M : ℝ≥0∞) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < 1) (K : Finset κ) (e : κ → ι → Z) (he : ∀ k, Injective (e k))
    (φ : (k : κ) → (i : ι) → V (e k i) → ℝ≥0∞) (c : ℝ≥0∞)
    (h : ∀ g, fixed g p true ≤ ∑ k ∈ K, c * ∏ i, φ k i (g (e k i)) + M * fixed g p' true ^ θ) :
    lazy ν p (fun _ => none) true ≤ ∑ k ∈ K, c * ∏ i, avg (ν (e k i)) (φ k i) + M * lazy ν p' (fun _ => none) true ^ θ := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have o (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  have m := measurable_fixed p' indB
  have m' (k : κ) := measurable_points (e k) (φ k) univ
  simp only [← avg_true, lazy_eq_integral, o] at h ⊢
  refine (lintegral_mono h).trans ?_
  rw [lintegral_add_right _ ((m.pow_const θ).const_mul M), lintegral_const_mul _ (m.pow_const θ),
    lintegral_finsetSum _ fun k _ => (m' k).const_mul c]
  refine add_le_add (le_of_eq (sum_congr rfl fun k _ => ?_)) (mul_le_mul_right (lintegral_power _ m h0 h1) M)
  rw [lintegral_const_mul _ (m' k), lintegral_points ν (he k)]
end Moulin.Proof.Chain.Move
