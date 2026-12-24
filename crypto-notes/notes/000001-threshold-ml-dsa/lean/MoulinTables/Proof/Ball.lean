import MoulinTables.Proof.Plan
import Common.KeyOnly.Main

/-! # A simulation that is close for most functions on seeds -/
noncomputable section
namespace MoulinTables.Ball
open Common Common.KeyOnly Classical Function MeasureTheory Hop
open scoped ENNReal

section Restrict
variable {Z I W : Type} [Fintype I] [Fintype W] [Nonempty W] [MeasurableSpace W] [DiscreteMeasurableSpace W] {e : I → Z}
theorem measurable_part (S : Set (I → W)) : MeasurableSet {g : Z → W | (fun i => g (e i)) ∈ S} :=
  (Measurable.of_eval (f := fun (g : Z → W) i => g (e i)) fun i => measurable_pi_apply (e i)) S.toFinite.measurableSet
/-- The values of a drawn function at finitely many points are uniform. -/
theorem whole_point [fi : Fintype (I → W)] (he : Injective e) (b : I → W) :
    whole (V := fun _ : Z => W) (fun _ => unif W) {g | (fun i => g (e i)) = b} = unif (I → W) b := by
  obtain rfl : fi = Pi.instFintype := Subsingleton.elim _ _
  have s : {g : Z → W | (fun i => g (e i)) = b} = Set.pi (Finset.univ.image e : Finset Z) fun z => {extend e b (fun _ => Classical.arbitrary W) z} := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_pi, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.forall_mem_range, he.extend_apply,
      Set.mem_singleton_iff, funext_iff]
  rw [s, whole, Measure.infinitePi_pi _ fun _ _ => MeasurableSet.singleton _]
  simp only [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _), unif_apply, Finset.prod_const, Finset.card_image_of_injective _ he,
    Finset.card_univ, Fintype.card_fun, Nat.cast_pow, ENNReal.inv_pow]
theorem whole_part [Fintype (I → W)] (he : Injective e) (S : Set (I → W)) :
    whole (V := fun _ : Z => W) (fun _ => unif W) {g | (fun i => g (e i)) ∈ S} ≤ (unif (I → W)).toOuterMeasure S := by
  have s : {g : Z → W | (fun i => g (e i)) ∈ S} = ⋃ b : I → W, {g | (fun i => g (e i)) = b ∧ b ∈ S} := by
    ext g; simp
  rw [s, PMF.toOuterMeasure_apply]
  refine (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun b => ?_)
  by_cases hb : b ∈ S
  · simp only [hb, and_true, Set.indicator_of_mem, whole_point he, le_refl]
  · simp [hb]
end Restrict

/-- An affine bound under each fixed function, with a part that is small for most functions on seeds. -/
theorem lift {K : Type} (μ : PMF K) (bad : K → (Seed → Out) → Prop) (p p₁ p₂ p₃ : P Prop) (c d δ : ℝ≥0∞)
    (few : ∀ k, (unif (Seed → Out)).toOuterMeasure {b | bad k b} ≤ δ)
    (h : ∀ g, fixed (V := fun _ => Out) g p True ≤ c * (fixed (V := fun _ => Out) g p₁ True + fixed (V := fun _ => Out) g p₂ True +
      fixed (V := fun _ => Out) g p₃ True) + d + mean μ fun k => ind (bad k fun ct => g (List.ofFn ct))) :
    law p (fun _ => none) True ≤ c * (law p₁ (fun _ => none) True + law p₂ (fun _ => none) True + law p₃ (fun _ => none) True) + d + δ := by
  let _ : MeasurableSpace Out := ⊤
  have : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
  have m (p : P Prop) : Measurable fun g => avg (fixed (V := fun _ => Out) (cover (fun _ => none) g) p) fun a => if a then 1 else 0 :=
    (measurable_fixed p _).comp (measurable_cover _)
  have last : ∫⁻ g, (mean μ fun k => ind (bad k fun ct => g (List.ofFn ct))) ∂whole (V := fun _ : Bytes => Out) (fun _ => unif Out) ≤ δ := by
    have ms (k) : MeasurableSet {g : Bytes → Out | bad k fun ct => g (List.ofFn ct)} := measurable_part {b | bad k b}
    have e (k) : (fun g : Bytes → Out => ind (bad k fun ct => g (List.ofFn ct))) =
        Set.indicator {g | bad k fun ct => g (List.ofFn ct)} 1 := by
      funext g; simp only [ind, Set.indicator, Set.mem_setOf_eq, Pi.one_apply]
    have := μ.support_countable.to_subtype
    simp only [mean, tsum_support μ]
    rw [lintegral_tsum fun k : μ.support => by
      exact (Measurable.const_mul (by rw [e]; exact measurable_one.indicator (ms _)) _).aemeasurable]
    refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) ((tsum_support μ fun _ => δ).ge.trans (mean_const μ δ).le)
    rw [lintegral_const_mul _ (by rw [e]; exact measurable_one.indicator (ms _)), e, lintegral_indicator_one (ms _)]
    gcongr
    exact (whole_part (e := fun ct : Seed => (List.ofFn ct : Bytes)) List.ofFn_injective {b | bad k b}).trans (few _)
  simp only [Ladder.law_eq_lazy, ← Whole.avg_true, lazy_eq_integral] at h ⊢
  rw [← lintegral_add_left (m p₁), ← lintegral_add_left ((m p₁).fun_add (m p₂)),
    ← lintegral_const_mul c (((m p₁).fun_add (m p₂)).fun_add (m p₃))]
  refine (lintegral_mono fun g => h _).trans ?_
  rw [lintegral_add_left (((((m p₁).fun_add (m p₂)).fun_add (m p₃)).const_mul c).fun_add measurable_const),
    lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  exact add_le_add_right last _

theorem _root_.MoulinTables.ordinaryBall : OrdinaryBall := by
  intro S C χ good l δ y A v n w ok key close hδ few hε light sends bounds hy bound
  refine near_mono (halves S C χ A v n w hε light sends bounds).1 ?_
  have clash := clash_le A χ (S.simStart, [], fun _ => none) (simHost S) (·.2.1) (·.2.2) (fun _ _ _ => rfl) rfl
    (spends_simHost light.sim) sends bounds
  obtain ⟨-, -, c, d, hc, hd, line, touch⟩ := tangent ok hy
  have h := lift (ideal χ) (fun k b => ¬ good k b) (written S C A) (forging S χ A) (clashing S χ A) (looping χ) (.ofReal c) (.ofReal d)
    (.ofReal δ) few fun g => by
      rw [fixed_written, fixed_forging, fixed_clashing, fixed_looping, ← mean_add, ← mean_add, key]
      refine (mean_le_add_bad _ (B := fun k => ¬ good k fun ct => g (List.ofFn ct))
        (g' := fun k => .ofReal c * mean (simRun S A g k.pub) (fun r => ind (wins g k.pub.pk r.1 r.2.2)) + .ofReal d)
        (fun _ => measure_le_one ..) fun k _ hk => ?_).trans ?_
      · have h := (close (fun ct => g (List.ofFn ct)) k (not_not.1 hk) (KeyOnly.around g S k.pub.pk A)).trans (line _ ENNReal.toReal_nonneg)
        simp only [Run.odds] at h
        rw [sim_eq] at h
        rw [← ENNReal.ofReal_toReal (mean_ind_ne_top (simRun S A g k.pub) _), ← ENNReal.ofReal_mul hc,
          ← ENNReal.ofReal_add (by positivity) hd]
        exact (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le_one ..))).ge.trans
          (ENNReal.ofReal_le_ofReal h)
      · rw [mean_add_const, mean_mul]
        gcongr
        exact mean_mono _ fun k _ => sim_le S A g k.pub
  have t1 := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := c))
    (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨law_top (forging S χ A), law_top (clashing S χ A)⟩, law_top (looping χ)⟩)
  have t2 := ENNReal.add_ne_top.2 ⟨t1, ENNReal.ofReal_ne_top (r := d)⟩
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t2, ENNReal.ofReal_ne_top⟩) h
  rw [ENNReal.toReal_add t2 ENNReal.ofReal_ne_top, ENNReal.toReal_add t1 ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨law_top _, law_top _⟩) (law_top _), ENNReal.toReal_add (law_top _) (law_top _),
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal hδ, ENNReal.toReal_ofReal hd] at h
  have e := forging_eq (χ := χ) A; have e' := looping_le (χ := χ)
  rw [← e] at bound
  have all : Pr (forging S χ A) + Pr (clashing S χ A) + Pr (looping χ) ≤ y :=
    le_trans (add_le_add (add_le_add_right clash _) e') bound
  have := mul_le_mul_of_nonneg_left all hc
  unfold Pr at *
  linarith

end MoulinTables.Ball
