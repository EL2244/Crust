import Common.Tools.Law
import Mathlib.Probability.ProductMeasure
/-! # Random oracles as one table drawn at the start

A game with random oracles answers each new question by a fresh draw. Drawing the whole table of answers at the start
and answering from it gives the same chance of each result: the mean over tables of the chance under fixed answers. -/
noncomputable section
namespace Refine.Tables
open Classical Common MeasureTheory Function
open scoped ENNReal

variable {Z : Type} {V : Z → Type} [∀ z, MeasurableSpace (V z)] [∀ z, MeasurableSingletonClass (V z)]
  [∀ z, Fintype (V z)] (ν : (z : Z) → PMF (V z))

/-- The factor at z: the answer that the table holds, or a fresh draw. -/
def factor (T : (z : Z) → Option (V z)) (z : Z) : Measure (V z) :=
  match T z with
  | some v => Measure.dirac v
  | none => (ν z).toMeasure
instance (T : (z : Z) → Option (V z)) (z : Z) : IsProbabilityMeasure (factor ν T z) := by
  unfold factor; split <;> infer_instance
/-- The tables that agree with T where it holds an answer. -/
def tables (T : (z : Z) → Option (V z)) : Measure ((z : Z) → V z) := Measure.infinitePi (factor ν T)
instance (T : (z : Z) → Option (V z)) : IsProbabilityMeasure (tables ν T) := by unfold tables; infer_instance

/-- A sum weighted by a distribution runs over its countable support. -/
theorem tsum_support {β : Type} (p : PMF β) (g : β → ℝ≥0∞) : ∑' b, p b * g b = ∑' b : p.support, p b * g b := by
  rw [tsum_subtype p.support (fun b => p b * g b)]
  congr 1; funext b
  by_cases h : b ∈ p.support
  · simp [h]
  · simp [(PMF.mem_support_iff p b).not.1 h |> not_not.1]

theorem measurable_eval_eq (z : Z) (v : V z) : MeasurableSet {O : (z : Z) → V z | O z = v} :=
  measurable_pi_apply z (measurableSet_singleton v)

/-- A function of the answer at z and of the table is measurable if it is for each answer. -/
theorem measurable_at {z} {f : V z → ((z : Z) → V z) → ℝ≥0∞} (h : ∀ v, Measurable (f v)) :
    Measurable fun O : (z : Z) → V z => f (O z) O := by
  have e : (fun O : (z : Z) → V z => f (O z) O) = fun O => ∑ v, {O' | O' z = v}.indicator (f v) O := by
    funext O
    rw [Finset.sum_eq_single (O z) (fun b _ hb => Set.indicator_of_notMem (by simpa using Ne.symm hb) _)
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [e]
  exact Finset.measurable_sum _ fun v _ => (h v).indicator (measurable_eval_eq z v)

theorem measurable_fixed {α : Type} (p : Prog Z V α) (a : α) : Measurable fun O : (z : Z) → V z => fixed O p a := by
  induction p with
  | ret b => exact measurable_const
  | draw q k ih =>
    simp only [fixed, PMF.bind_apply, tsum_support]
    have := q.support_countable.to_subtype
    exact Measurable.ennreal_tsum fun b => (ih b).const_mul _
  | ask z k ih =>
    simp only [fixed]
    exact measurable_at fun v => ih v

theorem tables_update (T : (z : Z) → Option (V z)) (z : Z) (h : T z = none) :
    tables ν T = ∑ v, ν z v • tables ν (update T z (some v)) := by
  symm
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  simp only [Measure.coe_finsetSum, Measure.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tables]
  simp_rw [Measure.infinitePi_pi _ (fun i _ => ht i)]
  by_cases hz : z ∈ s
  · have e : ∀ v, ∏ i ∈ s, factor ν (update T z (some v)) i (t i) =
        (Measure.dirac v) (t z) * ∏ i ∈ s.erase z, factor ν T i (t i) := by
      intro v
      rw [← Finset.mul_prod_erase s _ hz]
      congr 1
      · simp [factor]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have : i ≠ z := Finset.ne_of_mem_erase hi
        simp [factor, update_of_ne this]
    simp_rw [e, ← mul_assoc, ← Finset.sum_mul]
    rw [← Finset.mul_prod_erase s _ hz]
    congr 1
    simp only [factor, h, Measure.dirac_apply' _ (ht z), PMF.toMeasure_apply_fintype (p := ν z) (t z)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ t z <;> simp [hx]
  · have e : ∀ v, ∏ i ∈ s, factor ν (update T z (some v)) i (t i) = ∏ i ∈ s, factor ν T i (t i) := by
      intro v
      refine Finset.prod_congr rfl fun i hi => ?_
      have : i ≠ z := fun e => hz (e ▸ hi)
      simp [factor, update_of_ne this]
    simp_rw [e, ← Finset.sum_mul]
    have : ∑ v, ν z v = 1 := by
      have := measure_univ (μ := (ν z).toMeasure)
      rwa [PMF.toMeasure_apply_fintype, Set.indicator_univ] at this
    rw [this, one_mul]

theorem ae_update (T : (z : Z) → Option (V z)) (z : Z) (v : V z) :
    ∀ᵐ O ∂tables ν (update T z (some v)), O z = v := by
  rw [ae_iff]
  have : {O : (z : Z) → V z | ¬ O z = v} = (fun O : (z : Z) → V z => O z) ⁻¹' {v}ᶜ := rfl
  rw [this, ← Measure.map_apply (measurable_pi_apply z) (measurableSet_singleton v).compl, tables,
    Measure.infinitePi_map_eval]
  simp [factor]

theorem ae_some (T : (z : Z) → Option (V z)) (z : Z) (v : V z) (h : T z = some v) :
    ∀ᵐ O ∂tables ν T, O z = v := by
  have e : T = update T z (some v) := by rw [← h, update_eq_self]
  rw [e]; exact ae_update ν T z v

/-- The mean over the tables that agree with T of the law under fixed answers is the lazy law from T. -/
theorem lintegral_fixed {α : Type} (p : Prog Z V α) (T : (z : Z) → Option (V z)) (a : α) :
    ∫⁻ O, fixed O p a ∂tables ν T = lazy ν p T a := by
  induction p generalizing T with
  | ret b =>
    simp only [fixed, lazy]
    rw [lintegral_const, measure_univ, mul_one]
  | draw q k ih =>
    simp only [fixed, lazy, PMF.bind_apply, tsum_support]
    have := q.support_countable.to_subtype
    rw [lintegral_tsum fun b : q.support => ((measurable_fixed (k b) a).const_mul _).aemeasurable]
    congr 1; funext b
    rw [lintegral_const_mul _ (measurable_fixed (k b) a), ih]
  | ask z k ih =>
    simp only [fixed, lazy]
    cases hz : T z with
    | some v =>
      rw [← ih v T]
      exact lintegral_congr_ae ((ae_some ν T z v hz).mono fun O e => by simp [e])
    | none =>
      rw [tables_update ν T z hz, lintegral_finsetSum_measure, PMF.bind_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [lintegral_smul_measure, ← ih v]
      congr 1
      exact lintegral_congr_ae ((ae_update ν T z v).mono fun O e => by simp [e])

instance : IsProbabilityMeasure (Measure.infinitePi fun z => (ν z).toMeasure) := inferInstance

theorem tables_none : tables ν (fun _ => none) = Measure.infinitePi fun z => (ν z).toMeasure := rfl

/-- **(a)** The chance of a game under fixed answers is measurable in the table. -/
theorem measurable_pr (G : Prog Z V Prop) : Measurable fun O : (z : Z) → V z => (Env.fixed O).Pr G := by
  simp only [Env.Pr, Env.law_fixed]
  exact (measurable_fixed G True).ennreal_toReal

/-- **(b)** Its mean over tables drawn entry by entry is the chance under random oracles. -/
theorem integral_pr (G : Prog Z V Prop) :
    ∫ O, (Env.fixed O).Pr G ∂(Measure.infinitePi fun z => (ν z).toMeasure) = (Env.random ν).Pr G := by
  simp only [Env.Pr, Env.law_fixed, Env.law_random]
  rw [integral_toReal (measurable_fixed G True).aemeasurable (ae_of_all _ fun O => PMF.apply_lt_top _ _)]
  rw [← tables_none, lintegral_fixed]
end Refine.Tables
