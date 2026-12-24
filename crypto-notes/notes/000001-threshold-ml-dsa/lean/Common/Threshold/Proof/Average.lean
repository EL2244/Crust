import Common.Tools.Law
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
/-! # A random oracle is a fixed function drawn ahead

The chance of a result under random oracles is the mean, over functions whose values are drawn independently, of its
chance under those fixed functions. So a bound between games that holds at each fixed function holds in the random
oracle model. The answers range over countable types, and the inputs over any type. -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Function Common MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Z α : Type} {V : Z → Type} [∀ z, Countable (V z)]

theorem bind_apply_support {β : Type} (q : PMF β) (f : β → PMF α) (a : α) :
    q.bind f a = ∑' b : q.support, q b * f b a := by
  rw [PMF.bind_apply]
  exact (tsum_subtype_eq_of_support_subset (f := fun b => q b * f b a) fun b hb => (PMF.mem_support_iff _ _).mpr
    fun e => hb (by simp [e])).symm

section Measurable
variable [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)]

/-- The indicator that the function takes the value `v` at `z`. -/
def hit (z : Z) (v : V z) (g : (z : Z) → V z) : ℝ≥0∞ := ({v} : Set (V z)).indicator 1 (g z)
omit [∀ z, Countable (V z)] in
theorem measurable_point (z : Z) (v : V z) : Measurable (({v} : Set (V z)).indicator (1 : V z → ℝ≥0∞)) :=
  Measurable.of_discrete
omit [∀ z, Countable (V z)] [∀ z, MeasurableSpace (V z)] [∀ z, DiscreteMeasurableSpace (V z)] in
theorem tsum_hit (z : Z) (g : (z : Z) → V z) (φ : V z → ℝ≥0∞) : ∑' v, hit z v g * φ v = φ (g z) := by
  rw [tsum_eq_single (g z) fun v hv => by simp [hit, hv.symm]]
  simp [hit]

theorem measurable_fixed (p : Prog Z V α) (a : α) : Measurable fun g => fixed g p a := by
  induction p with
  | ret b => exact measurable_const
  | draw q k ih =>
    have := q.support_countable.to_subtype
    simp only [fixed, bind_apply_support]
    exact Measurable.ennreal_tsum fun b => (ih b).const_mul _
  | ask z k ih =>
    have : (fun g => fixed g (.ask z k) a) = fun g => ∑' v, hit z v g * fixed g (k v) a :=
      funext fun g => (tsum_hit z g fun v => fixed g (k v) a).symm
    rw [this]
    exact Measurable.ennreal_tsum fun v => ((measurable_point z v).comp (measurable_pi_apply z)).mul (ih v)

/-- The function that follows the table where it has a value, and `g` elsewhere. -/
def fill (T : (z : Z) → Option (V z)) (g : (z : Z) → V z) : (z : Z) → V z := fun z => (T z).getD (g z)
omit [∀ z, Countable (V z)] [∀ z, DiscreteMeasurableSpace (V z)] in
theorem measurable_fill (T : (z : Z) → Option (V z)) (m : MeasurableSpace ((z : Z) → V z))
    (hm : ∀ z, T z = none → Measurable[m] fun g : (z : Z) → V z => g z) : @Measurable _ _ m MeasurableSpace.pi (fill T) := by
  refine measurable_pi_iff.mpr fun z => ?_
  unfold fill
  cases e : T z with
  | none => exact hm z e
  | some v => exact measurable_const

variable (ν : (z : Z) → PMF (V z))
/-- Functions whose values are independent, with the distribution `ν z` at `z`. -/
def drawn : Measure ((z : Z) → V z) := Measure.infinitePi fun z => (ν z).toMeasure
instance : IsProbabilityMeasure (drawn ν) := by unfold drawn; infer_instance

/-- The value at `z` is independent of what does not read it. -/
theorem lintegral_hit_mul (z : Z) (v : V z) (T : (z : Z) → Option (V z)) (hT : T z ≠ none) (φ : ((z : Z) → V z) → ℝ≥0∞)
    (hφ : Measurable φ) : ∫⁻ g, hit z v g * φ (fill T g) ∂drawn ν = ν z v * ∫⁻ g, φ (fill T g) ∂drawn ν := by
  let m (y : Z) : MeasurableSpace ((z : Z) → V z) := MeasurableSpace.comap (fun g => g y) inferInstance
  have le : ∀ y, m y ≤ MeasurableSpace.pi := fun y => (measurable_pi_apply y).comap_le
  have ind : iIndep m (drawn ν) :=
    (iIndepFun_infinitePi (P := fun z => (ν z).toMeasure) (X := fun _ x => x) fun _ => measurable_id).iIndep
  have sep := indep_iSup_of_disjoint le ind (S := {z}) (T := {z}ᶜ) disjoint_compl_right
  have at_ (s : Set Z) (y : Z) (hy : y ∈ s) : Measurable[⨆ i ∈ s, m i] fun g : (z : Z) → V z => g y :=
    measurable_iff_comap_le.mpr (le_iSup₂_of_le (f := fun i (_ : i ∈ s) => m i) y hy le_rfl)
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace (f := hit z v) (g := fun g => φ (fill T g))
    (iSup₂_le fun i _ => le i) (iSup₂_le fun i _ => le i) sep ((measurable_point z v).comp (at_ {z} z rfl))
    (hφ.comp (measurable_fill T _ fun y hy => at_ {z}ᶜ y fun e => hT (e ▸ hy)))]
  congr 1
  have := lintegral_map (μ := drawn ν) (measurable_point z v) (measurable_pi_apply z)
  unfold hit
  rw [← this, drawn, Measure.infinitePi_map_eval, lintegral_indicator_one (MeasurableSet.of_discrete),
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]

theorem lazy_eq_lintegral (p : Prog Z V α) (a : α) (T : (z : Z) → Option (V z)) :
    lazy ν p T a = ∫⁻ g, fixed (fill T g) p a ∂drawn ν := by
  have meas (q : Prog Z V α) (T : (z : Z) → Option (V z)) : Measurable fun g => fixed (fill T g) q a :=
    (measurable_fixed q a).comp (measurable_fill T _ fun z _ => measurable_pi_apply z)
  induction p generalizing T with
  | ret b => simp [lazy, fixed]
  | draw q k ih =>
    have := q.support_countable.to_subtype
    simp only [lazy, fixed, bind_apply_support, ih]
    rw [lintegral_tsum fun b => ((meas _ T).const_mul _).aemeasurable]
    exact tsum_congr fun b => (lintegral_const_mul _ (meas _ T)).symm
  | ask z k ih =>
    cases e : T z with
    | some v =>
      have : ∀ g, fill T g z = v := fun g => by simp [fill, e]
      simp only [lazy, e, fixed, this, ih]
    | none =>
      have : ∀ g, fixed (fill T g) (.ask z k) a = ∑' v, hit z v g * fixed (fill (update T z (some v)) g) (k v) a := by
        intro g
        rw [tsum_hit z g fun v => fixed (fill (update T z (some v)) g) (k v) a]
        have same : fill (update T z (some (g z))) g = fill T g := by
          funext y
          by_cases hy : y = z
          · subst hy; simp [fill, e]
          · simp [fill, update_of_ne hy]
        have at_z : fill T g z = g z := by simp [fill, e]
        rw [same, fixed, at_z]
      simp only [this, lazy, e, PMF.bind_apply, ih]
      rw [lintegral_tsum (f := fun v g => hit z v g * fixed (fill (update T z (some v)) g) (k v) a)
        fun v => (((measurable_point z v).comp (measurable_pi_apply z)).mul (meas _ _)).aemeasurable]
      exact tsum_congr fun v => (lintegral_hit_mul ν z v _ (by simp) _ (measurable_fixed (k v) a)).symm
end Measurable

/-- A bound on one game by a sum of games, at each fixed function, holds in the random oracle model. -/
theorem random_le_sum {ι : Type} (ν : (z : Z) → PMF (V z)) (s : Finset ι) (p : Prog Z V Prop) (q : ι → Prog Z V Prop)
    (h : ∀ g, (Env.fixed g).Pr p ≤ ∑ i ∈ s, (Env.fixed g).Pr (q i)) :
    (Env.random ν).Pr p ≤ ∑ i ∈ s, (Env.random ν).Pr (q i) := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have fill0 : ∀ g : (z : Z) → V z, fill (fun _ => none) g = g := fun _ => rfl
  simp only [Env.Pr, Env.law_random, Env.law_fixed] at h ⊢
  rw [← ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i _ => PMF.apply_ne_top _ _) ?_
  simp only [lazy_eq_lintegral, fill0]
  rw [← lintegral_finsetSum s fun i _ => measurable_fixed (q i) True]
  refine lintegral_mono fun g => ?_
  have := h g
  rw [← ENNReal.toReal_sum fun i _ => PMF.apply_ne_top _ _] at this
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) (ENNReal.sum_ne_top.mpr fun i _ => PMF.apply_ne_top _ _)).mp this
end Common.Threshold.Witness
