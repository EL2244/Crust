import Common.OracleGames.Statement.Tools
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # A drawn oracle as an integral over fixed oracles -/
noncomputable section
namespace Common
open Classical Function MeasureTheory
open scoped ENNReal
variable {Z α : Type} {V : Z → Type}

/-- A sum weighted by a law runs over the support, which is countable. -/
theorem tsum_support {β : Type} (p : PMF β) (f : β → ℝ≥0∞) : ∑' b, p b * f b = ∑' b : p.support, p b * f b := by
  refine (tsum_subtype_eq_of_support_subset (f := fun b => p b * f b) fun b hb => ?_).symm
  exact fun h => hb (by simp [h])
/-- The table T laid over the function g. -/
def cover (T : (z : Z) → Option (V z)) (g : (z : Z) → V z) : (z : Z) → V z := fun z => (T z).getD (g z)
theorem cover_update {T : (z : Z) → Option (V z)} {z : Z} (h : T z = none) (g : (z : Z) → V z) (v : V z) :
    cover T (update g z v) = cover (update T z (some v)) g := by
  funext y
  by_cases e : y = z
  · subst e; simp [cover, h]
  · simp [cover, update_of_ne e]

section
variable [∀ z, MeasurableSpace (V z)]
theorem measurable_cover (T : (z : Z) → Option (V z)) : Measurable (cover T) := by
  refine Measurable.of_eval fun z => ?_
  cases h : T z with
  | some v => simp [cover, h]
  | none => simpa [cover, h] using measurable_pi_apply z
theorem measurable_fixed [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)] (p : Prog Z V α) (φ : α → ℝ≥0∞) : Measurable fun g => avg (fixed g p) φ := by
  induction p with
  | ret a => simp [fixed, avg_pure]
  | draw p k ih =>
    simp only [fixed, avg_bind, tsum_support p]
    have := p.support_countable.to_subtype
    exact Measurable.tsum fun b => (ih b).const_mul _
  | ask z k ih =>
    have m : Measurable fun x : V z × ((y : Z) → V y) => avg (fixed x.2 (k x.1)) φ :=
      measurable_from_prod_countable_right fun v => ih v
    exact m.comp ((measurable_pi_apply z).prodMk measurable_id)
variable (ν : (z : Z) → PMF (V z))
/-- The law of all values, drawn whole. -/
def whole : Measure ((z : Z) → V z) := Measure.infinitePi fun z => (ν z).toMeasure
instance : IsProbabilityMeasure (whole ν) := by unfold whole; infer_instance
/-- A new draw put at z keeps the law of the whole. -/
theorem whole_update (z : Z) :
    ((ν z).toMeasure.prod (whole ν)).map (fun x => update x.2 z x.1) = whole ν := by
  have mu : Measurable fun x : V z × ((y : Z) → V y) => update x.2 z x.1 :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply mu (MeasurableSet.pi s.countable_toSet fun i _ => ht i)]
  by_cases hz : z ∈ s
  · have e : (fun x : V z × ((y : Z) → V y) => update x.2 z x.1) ⁻¹' Set.pi s t = t z ×ˢ Set.pi (s.erase z) t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_erase]
      refine ⟨fun h => ⟨by simpa using h z hz, fun i hi => by simpa [update_of_ne hi.1] using h i hi.2⟩, fun h i hi => ?_⟩
      by_cases e : i = z
      · subst e; simpa using h.1
      · simpa [update_of_ne e] using h.2 i ⟨e, hi⟩
    rw [e, Measure.prod_prod, whole, Measure.infinitePi_pi _ fun i _ => ht i, Finset.mul_prod_erase s (fun i => (ν i).toMeasure (t i)) hz]
  · have e : (fun x : V z × ((y : Z) → V y) => update x.2 z x.1) ⁻¹' Set.pi s t = Set.univ ×ˢ Set.pi s t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Set.mem_univ, true_and]
      exact forall₂_congr fun i hi => by rw [update_of_ne fun (e : i = z) => hz (e ▸ hi)]
    rw [e, Measure.prod_prod, whole, Measure.infinitePi_pi _ fun i _ => ht i, measure_univ, one_mul]
variable [∀ z, DiscreteMeasurableSpace (V z)] [∀ z, Countable (V z)]
/-- The integral of a function of g z and g, with the value at z drawn apart. -/
theorem lintegral_redraw (z : Z) (F : V z → ((y : Z) → V y) → ℝ≥0∞) (hF : ∀ v, Measurable (F v)) :
    ∫⁻ g, F (g z) g ∂whole ν = ∑' v, ν z v * ∫⁻ g, F v (update g z v) ∂whole ν := by
  have mu : Measurable fun x : V z × ((y : Z) → V y) => update x.2 z x.1 :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  have m : Measurable fun x : V z × ((y : Z) → V y) => F x.1 x.2 := measurable_from_prod_countable_right hF
  have m' : Measurable fun g : (y : Z) → V y => F (g z) g := m.comp ((measurable_pi_apply z).prodMk measurable_id)
  conv_lhs => rw [← whole_update ν z]
  rw [lintegral_map m' mu, lintegral_prod (fun x => F (update x.2 z x.1 z) (update x.2 z x.1)) (m'.comp mu).aemeasurable, lintegral_countable']
  refine tsum_congr fun v => ?_
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton v), mul_comm]
  simp only [update_self]
/-- The mean under drawn oracles is the integral of the means under fixed oracles that agree with the table. -/
theorem lazy_eq_integral (p : Prog Z V α) (φ : α → ℝ≥0∞) (T : (z : Z) → Option (V z)) :
    avg (lazy ν p T) φ = ∫⁻ g, avg (fixed (cover T g) p) φ ∂whole ν := by
  induction p generalizing T with
  | ret a => simp [lazy, fixed, avg_pure]
  | draw p k ih =>
    simp only [lazy, fixed, avg_bind, tsum_support p, ih]
    have := p.support_countable.to_subtype
    have m (b) : Measurable fun g => avg (fixed (cover T g) (k b)) φ := (measurable_fixed (k b) φ).comp (measurable_cover T)
    rw [lintegral_tsum fun b : p.support => ((m b).const_mul _).aemeasurable]
    exact tsum_congr fun b => (lintegral_const_mul _ (m b)).symm
  | ask z k ih =>
    cases h : T z with
    | some v =>
      have e (g) : cover T g z = v := by simp [cover, h]
      simp only [lazy, fixed, h, e, ih]
    | none =>
      have e (g) : cover T g z = g z := by simp [cover, h]
      simp only [lazy, fixed, h, e, avg_bind, ih]
      rw [lintegral_redraw ν z (fun v g => avg (fixed (cover T g) (k v)) φ)
        fun v => (measurable_fixed (k v) φ).comp (measurable_cover T)]
      simp only [cover_update h]
end

theorem averaged : Averaged := by
  intro Z α β V _ ν p p' φ φ' h
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  change avg _ φ ≤ avg _ φ'
  rw [lazy_eq_integral, lazy_eq_integral]
  exact lintegral_mono fun g => h _

/-- Witnesses for means at fixed oracles. A program that calls one point twice gets equal values at each fixed oracle,
and the mean of a program that returns the value differs between two fixed oracles. -/
def AveragedLives : Prop :=
  (∀ g : Unit → Bool, avg (fixed g (.ask () fun a => .ask () fun b => .ret (a == b) : Prog Unit (fun _ => Bool) Bool))
    (fun r => if r then 1 else 0) = 1) ∧
  ∃ g g' : Unit → Bool, avg (fixed g (call ())) (fun r => if r then 1 else 0) ≠ avg (fixed g' (call ())) fun r => if r then 1 else 0
theorem averagedLives : AveragedLives :=
  ⟨fun g => by simp [fixed, avg_pure], fun _ => true, fun _ => false, by simp [call, fixed, avg_pure]⟩
end Common
