import Mathlib
/-! # Means over uniform tables

Four facts on uniform functions between finite types: the chance of a box is a product, a table whose entries all pass a
test is uniform among such tables, an involution on pairs keeps the mean, and drawing some coordinates of a product measure
anew keeps the measure. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical MeasureTheory
open scoped ENNReal

theorem unif_outer {S : Type} [Fintype S] [Nonempty S] (t : Set S) :
    (PMF.uniformOfFintype S).toOuterMeasure t = Nat.card t / Fintype.card S := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, Nat.card_eq_fintype_card]
/-- The chance of a box under a uniform function is the product of the chances of its sides. -/
theorem unif_box {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S] [Fintype (K → S)] (t : K → Set S) :
    (PMF.uniformOfFintype (K → S)).toOuterMeasure {x | ∀ i, x i ∈ t i} = ∏ i, (PMF.uniformOfFintype S).toOuterMeasure (t i) := by
  simp only [unif_outer]
  have e : Nat.card {x : K → S | ∀ i, x i ∈ t i} = ∏ i, Nat.card (t i) :=
    (Nat.card_congr Equiv.subtypePiEquivPi).trans Nat.card_pi
  have c : Fintype.card (K → S) = Fintype.card S ^ Fintype.card K := by convert Fintype.card_fun (α := K) (β := S)
  rw [e, c]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Nat.cast_prod, Nat.cast_pow,
    ENNReal.inv_pow]
/-- Some entry of a uniform function fails a test with at most the count of entries times the chance for one. -/
theorem unif_some {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S] [Fintype (K → S)] (t : Set S) :
    (PMF.uniformOfFintype (K → S)).toOuterMeasure {x | ∃ i, x i ∈ t} ≤
      Fintype.card K * (PMF.uniformOfFintype S).toOuterMeasure t := by
  have one (i : K) : (PMF.uniformOfFintype (K → S)).toOuterMeasure {x | x i ∈ t} = (PMF.uniformOfFintype S).toOuterMeasure t := by
    have e : {x : K → S | x i ∈ t} = {x | ∀ j, x j ∈ (if j = i then t else Set.univ)} := by
      ext x
      exact ⟨fun h j => by split_ifs with c; exacts [c ▸ h, trivial], fun h => by simpa using h i⟩
    rw [e, unif_box, Finset.prod_eq_single i (fun j _ c => by
      rw [if_neg c]; exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)) (by simp), if_pos rfl]
  rw [Set.ofPred_exists]
  refine (measure_iUnion_fintype_le _ _).trans_eq ?_
  simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem unif_some_le {K S : Type} [Fintype K] [DecidableEq K] [Fintype S] [Nonempty S] [Fintype (K → S)] (P : S → Prop) {n : ℕ}
    {μ : ℝ} (hn : Fintype.card K = n) (hμ : (PMF.uniformOfFintype S).toOuterMeasure {s | ¬ P s} ≤ ENNReal.ofReal μ) :
    (PMF.uniformOfFintype (K → S)).toOuterMeasure {x | ∃ i, ¬ P (x i)} ≤ ENNReal.ofReal (n * μ) := by
  refine (unif_some {s | ¬ P s}).trans ((mul_le_mul_right hμ _).trans_eq ?_)
  rw [hn, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- A mean in which tables with a failing entry count as 1 is at most the chance of such a table plus the mean over tables
whose entries all pass. -/
theorem mean_passing {K S : Type} [Fintype (K → S)] [Nonempty (K → S)] (P : S → Prop) [Fintype (K → {s // P s})]
    [Nonempty (K → {s // P s})] [∀ x : K → S, Decidable (∀ i, P (x i))] (F : (K → {s // P s}) → ℝ≥0∞) :
    ∑' x, PMF.uniformOfFintype (K → S) x * (if h : ∀ i, P (x i) then F fun i => ⟨x i, h i⟩ else 1) ≤
      (PMF.uniformOfFintype (K → S)).toOuterMeasure {x | ∃ i, ¬ P (x i)} +
        ∑' y, PMF.uniformOfFintype (K → {s // P s}) y * F y := by
  let up : (K → {s // P s}) → K → S := fun y i => (y i).1
  have inj : Function.Injective up := fun y y' e => funext fun i => Subtype.ext (congrFun e i)
  have split (x : K → S) : PMF.uniformOfFintype (K → S) x * (if h : ∀ i, P (x i) then F fun i => ⟨x i, h i⟩ else 1) =
      Set.indicator {x | ∃ i, ¬ P (x i)} (PMF.uniformOfFintype (K → S)) x +
        PMF.uniformOfFintype (K → S) x * (if h : ∀ i, P (x i) then F fun i => ⟨x i, h i⟩ else 0) := by
    by_cases h : ∀ i, P (x i)
    · rw [dif_pos h, dif_pos h, Set.indicator_of_notMem (by simpa using h), zero_add]
    · rw [dif_neg h, dif_neg h, Set.indicator_of_mem (by simpa using h), mul_one, mul_zero, add_zero]
  simp only [split]
  rw [ENNReal.tsum_add, ← PMF.toOuterMeasure_apply]
  gcongr
  rw [← inj.tsum_eq fun x hx => ?_]
  · refine ENNReal.tsum_le_tsum fun y => ?_
    rw [dif_pos fun i => (y i).2, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
    gcongr
    exact Fintype.card_le_of_injective up inj
  · by_cases h : ∀ i, P (x i)
    · exact ⟨fun i => ⟨x i, h i⟩, rfl⟩
    · exact absurd (by simp only [dif_neg h, mul_zero]) hx

theorem mean_equiv {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (e : A ≃ B) (F : B → ℝ≥0∞) :
    ∑' a, PMF.uniformOfFintype A a * F (e a) = ∑' b, PMF.uniformOfFintype B b * F b := by
  simp only [PMF.uniformOfFintype_apply, Fintype.card_congr e]
  exact e.tsum_eq fun b => (Fintype.card B : ℝ≥0∞)⁻¹ * F b
theorem mean_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (F : A × B → ℝ≥0∞) :
    ∑' z, PMF.uniformOfFintype (A × B) z * F z =
      ∑' b, PMF.uniformOfFintype B b * ∑' a, PMF.uniformOfFintype A a * F (a, b) := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl (ENNReal.natCast_ne_top _)), mul_comm (Fintype.card A : ℝ≥0∞)⁻¹]
/-- If (a, b) ↦ (read b, put a b) is its own inverse, then put a b is uniform for uniform a and b. -/
theorem mean_put {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] (read : B → A) (put : A → B → B)
    (h1 : ∀ a b, read (put a b) = a) (h2 : ∀ a b, put (read b) (put a b) = b) (F : B → ℝ≥0∞) :
    ∑' b, PMF.uniformOfFintype B b * F b =
      ∑' b, PMF.uniformOfFintype B b * ∑' a, PMF.uniformOfFintype A a * F (put a b) := by
  have inv : Function.Involutive fun z : A × B => (read z.2, put z.1 z.2) := fun z => Prod.ext (h1 _ _) (h2 _ _)
  have e := mean_equiv inv.toPerm fun z => F z.2
  rw [mean_prod, mean_prod] at e
  refine Eq.trans ?_ e.symm
  simp only [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- The coordinates that S marks, drawn anew from their own distribution, leave a product measure as it was. -/
theorem mean_anew {ι C : Type} [Countable C] {X : ι → Type} [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] (p : PMF C) (S : ι → Prop) (val : C → ∀ i, X i)
    (hval : ∀ s : Finset ι, (∀ i ∈ s, S i) → ∀ t : ∀ i, Set (X i), (∀ i, MeasurableSet (t i)) →
      p.toOuterMeasure {c | ∀ i ∈ s, val c i ∈ t i} = ∏ i ∈ s, μ i (t i))
    (U : (∀ i, X i) → ℝ≥0∞) (hU : Measurable U) :
    (Measurable fun d : ∀ i, X i => ∑' c, p c * U fun i => if S i then val c i else d i) ∧
      ∫⁻ d, (∑' c, p c * U fun i => if S i then val c i else d i) ∂Measure.infinitePi μ = ∫⁻ d, U d ∂Measure.infinitePi μ := by
  let upd (c : C) (d : ∀ i, X i) : ∀ i, X i := fun i => if S i then val c i else d i
  have hm (c : C) : Measurable (upd c) := Measurable.of_eval fun i => by
    by_cases h : S i
    · simp only [upd, if_pos h]; exact measurable_const
    · simp only [upd, if_neg h]; exact measurable_pi_apply i
  have hU' (c : C) : Measurable fun d => p c * U (upd c d) := (hU.comp (hm c)).const_mul _
  refine ⟨Measurable.tsum hU', ?_⟩
  have key : Measure.sum (fun c => p c • (Measure.infinitePi μ).map (upd c)) = Measure.infinitePi μ := by
    refine Measure.eq_infinitePi μ fun s t ht => ?_
    have mp (s : Finset ι) : MeasurableSet (Set.pi s t) := MeasurableSet.pi s.countable_toSet fun i _ => ht i
    rw [Measure.sum_apply _ (mp s), ← Finset.prod_filter_mul_prod_filter_not s S,
      ← hval (s.filter S) (fun i hi => (Finset.mem_filter.1 hi).2) t ht, ← Measure.infinitePi_pi μ fun i _ => ht i,
      PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun c => ?_
    rw [Measure.smul_apply, Measure.map_apply (hm c) (mp s), smul_eq_mul]
    by_cases h : ∀ i ∈ s.filter S, val c i ∈ t i
    · rw [Set.indicator_of_mem (show c ∈ {c | ∀ i ∈ s.filter S, val c i ∈ t i} from h)]
      congr 2
      ext d
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_filter, upd]
      refine ⟨fun hd i hi => by simpa [hi.2] using hd i hi.1, fun hd i hi => ?_⟩
      split_ifs with c'
      · exact h i (Finset.mem_filter.2 ⟨hi, c'⟩)
      · exact hd i ⟨hi, c'⟩
    · rw [Set.indicator_of_notMem (show c ∉ {c | ∀ i ∈ s.filter S, val c i ∈ t i} from h), zero_mul]
      have e : upd c ⁻¹' Set.pi s t = ∅ := Set.eq_empty_of_forall_notMem fun d hd => h fun i hi => by
        have := hd i (Finset.mem_filter.1 hi).1
        simpa [upd, (Finset.mem_filter.1 hi).2] using this
      rw [e, measure_empty, mul_zero]
  conv_rhs => rw [← key]
  rw [lintegral_tsum fun c => (hU' c).aemeasurable, lintegral_sum_measure]
  refine tsum_congr fun c => ?_
  rw [lintegral_smul_measure, lintegral_map hU (hm c), smul_eq_mul]
  exact lintegral_const_mul _ (hU.comp (hm c))
end Refine.MoulinMajorityFull.Stock
