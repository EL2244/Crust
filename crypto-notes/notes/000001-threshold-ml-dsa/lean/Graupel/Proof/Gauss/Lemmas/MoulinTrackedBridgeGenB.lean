import Graupel.Proof.Gauss.Lemmas.MoulinTrackedBridgeGenA
import Graupel.Proof.Gauss.Lemmas.RenyiChain
open Graupel.Rejection.Abstract Shared.MldsaGraupel

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Mldsa.MoulinTracked.Gen

section
variable {X C M A0 : Type} [MeasurableSpace X] [DiscreteMeasurableSpace X] [MeasurableSpace C]
  [MeasurableSpace M] [MeasurableSpace A0]

def Late {n : ℕ} (t : ℕ) (φ : X → (Fin n → C) → ℝ≥0∞) : Prop :=
  ∀ x a a', (∀ i : Fin n, t ≤ i.val → a i = a' i) → φ x a = φ x a'

variable (μ0 : Measure A0) [IsProbabilityMeasure μ0] (ν : Measure C) [IsProbabilityMeasure ν]
  (Rk : Kernel X M) [IsMarkovKernel Rk] (x0 : A0 → X) (f : X → C → M → X) (n : ℕ) (c0 : C)
  (init : PMF X) (Q : X → PMF X)

theorem genKey (hx0m : Measurable x0) (hx0 : μ0.map x0 = init.toMeasure)
    (hfm : ∀ x, Measurable fun p : C × M => f x p.1 p.2)
    (hfc : ∀ x, (Set.range fun p : C × M => f x p.1 p.2).Countable)
    (hQ : ∀ x, (ν.prod (Rk x)).map (fun p => f x p.1 p.2) = (Q x).toMeasure)
    (hrep : ∀ t, Measurable (replay n c0 x0 f t))
    (hrc : ∀ t, (Set.range (replay n c0 x0 f t)).Countable) :
    ∀ t ≤ n, ∀ φ : X → (Fin n → C) → ℝ≥0∞, (∀ x, Measurable (φ x)) → Late t φ →
      ∫⁻ h, φ (replay n c0 x0 f t h) (first t h).2
          ∂(run (μ0.prod (Measure.pi fun _ : Fin n => ν))
            (fun t => Rk.comap (replay n c0 x0 f t) (hrep t)) t) =
        ∑' x, WhiteoutG.run Q init t x * ∫⁻ a, φ x a ∂(Measure.pi fun _ : Fin n => ν) := by
  intro t
  induction t with
  | zero =>
    intro _ φ hφ _
    have hm : Measurable fun h : A0 × (Fin n → C) => φ (replay n c0 x0 f 0 h) h.2 :=
      meas_comp_cr (hrep 0) (hrc 0) measurable_snd hφ
    change ∫⁻ h, φ (replay n c0 x0 f 0 h) h.2 ∂(μ0.prod (Measure.pi fun _ : Fin n => ν)) = _
    rw [lintegral_prod _ hm.aemeasurable]
    calc ∫⁻ a0, ∫⁻ a, φ (replay n c0 x0 f 0 (a0, a)) a ∂(Measure.pi fun _ : Fin n => ν) ∂μ0
        = ∫⁻ x, (∫⁻ a, φ x a ∂(Measure.pi fun _ : Fin n => ν)) ∂(μ0.map x0) := by
          rw [lintegral_map Measurable.of_discrete hx0m]; rfl
      _ = _ := by rw [hx0, pmf_lintegral]; rfl
  | succ t ih =>
    intro ht φ hφ hL
    have htn : t < n := ht
    set π := Measure.pi fun _ : Fin n => ν with hπ
    set i : Fin n := ⟨t, htn⟩
    have hmeas : Measurable fun q : History (A0 × (Fin n → C)) (fun _ => M) t × M =>
        φ (replay n c0 x0 f (t + 1) q) (first (t + 1) q).2 :=
      meas_comp_cr (hrep (t + 1)) (hrc (t + 1)) ((measurable_first (t + 1)).snd) hφ
    have hfi : ∀ x, Measurable fun q : (Fin n → C) × M => f x (q.1 i) q.2 := fun x => by
      have hg : Measurable fun q : (Fin n → C) × M => (q.1 i, q.2) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
      exact (hfm x).comp hg
    have hfic : ∀ x, (Set.range fun q : (Fin n → C) × M => f x (q.1 i) q.2).Countable := by
      intro x
      refine (hfc x).mono ?_
      rintro _ ⟨q, rfl⟩
      exact ⟨(q.1 i, q.2), rfl⟩
    set ψ : X → (Fin n → C) → ℝ≥0∞ := fun x a => ∫⁻ o, φ (f x (a i) o) a ∂(Rk x) with hψ
    have hψm : ∀ x, Measurable (ψ x) := fun x =>
      (meas_comp_cr (hfi x) (hfic x) measurable_fst hφ).lintegral_prod_right'
    have hψL : Late t ψ := by
      intro x a a' haa
      simp only [hψ]
      rw [haa i le_rfl]
      refine lintegral_congr fun o => hL _ _ _ fun j hj => haa j (Nat.le_of_succ_le hj)
    change ∫⁻ q, φ (replay n c0 x0 f (t + 1) q) (first (t + 1) q).2
        ∂(run (μ0.prod π) (fun t => Rk.comap (replay n c0 x0 f t) (hrep t)) t ⊗ₘ
          Rk.comap (replay n c0 x0 f t) (hrep t)) = _
    have := Renyi.finite_law (μ0.prod π) (fun t => Rk.comap (replay n c0 x0 f t) (hrep t)) t
    rw [Measure.lintegral_compProd hmeas]
    have hstep : ∀ h, ∫⁻ o, φ (replay n c0 x0 f (t + 1) (h, o)) (first (t + 1) (h, o)).2
        ∂(Rk.comap (replay n c0 x0 f t) (hrep t) h) = ψ (replay n c0 x0 f t h) (first t h).2 := by
      intro h
      rw [Kernel.comap_apply]
      have hc : coin n c0 t (first t h) = (first t h).2 i := by simp [coin, htn, i]
      simp only [hψ]
      refine lintegral_congr fun o => ?_
      change φ (f (replay n c0 x0 f t h) (coin n c0 t (first t h)) o) (first t h).2 = _
      rw [hc]
    simp_rw [hstep]
    rw [ih (Nat.le_of_succ_le ht) ψ hψm hψL]
    have hper : ∀ x, ∫⁻ a, ψ x a ∂π = ∑' y, Q x y * ∫⁻ a, φ y a ∂π := by
      intro x
      set G : C → (Fin n → C) → ℝ≥0∞ := fun c a => ∫⁻ o, φ (f x c o) a ∂(Rk x) with hG
      have hGm : Measurable fun p : C × (Fin n → C) => G p.1 p.2 := by
        have hg : Measurable fun q : (C × (Fin n → C)) × M => (q.1.1, q.2) :=
          (measurable_fst.comp measurable_fst).prodMk measurable_snd
        have hfq : Measurable fun q : (C × (Fin n → C)) × M => f x q.1.1 q.2 := (hfm x).comp hg
        have : Measurable fun q : (C × (Fin n → C)) × M => φ (f x q.1.1 q.2) q.1.2 :=
          meas_comp_cr hfq
            ((hfc x).mono (by rintro _ ⟨q, rfl⟩; exact ⟨(q.1.1, q.2), rfl⟩))
            (measurable_snd.comp measurable_fst) hφ
        exact this.lintegral_prod_right'
      have hdep : ∀ c a a', (∀ j, j ≠ i → a j = a' j) → G c a = G c a' := by
        intro c a a' haa
        refine lintegral_congr fun o => hL _ _ _ fun j hj => haa j ?_
        intro hji; rw [hji] at hj; exact absurd hj (by simp [i])
      have h1 : ∫⁻ a, ψ x a ∂π = ∫⁻ a, G (a i) a ∂π := rfl
      rw [h1, resample ν i G hGm hdep]
      have h2 : ∀ a, ∫⁻ c, G c a ∂ν = ∑' y, Q x y * φ y a := by
        intro a
        have hm2 : Measurable fun p : C × M => φ (f x p.1 p.2) a :=
          meas_comp_cr (φ := fun y (_ : Unit) => φ y a) (g := fun _ : C × M => ()) (hfm x) (hfc x) measurable_const
            (fun _ => measurable_const)
        rw [show ∫⁻ c, G c a ∂ν = ∫⁻ p, φ (f x p.1 p.2) a ∂(ν.prod (Rk x)) from
          (lintegral_prod _ hm2.aemeasurable).symm]
        rw [← lintegral_map (f := fun y => φ y a) Measurable.of_discrete (hfm x), hQ, pmf_lintegral]
      simp_rw [h2]
      have : Countable ↥(Q x).support := (Q x).support_countable.to_subtype
      have hsub : ∀ a, ∑' y, Q x y * φ y a = ∑' y : ↥(Q x).support, Q x y * φ y a := fun a =>
        (tsum_subtype_eq_of_support_subset (f := fun y => Q x y * φ y a) (fun y hy => by
          simp only [Function.mem_support] at hy
          exact (PMF.mem_support_iff _ _).2 (left_ne_zero_of_mul hy))).symm
      simp_rw [hsub]
      rw [lintegral_tsum fun y : ↥(Q x).support => ((hφ y).const_mul _).aemeasurable]
      rw [← tsum_subtype_eq_of_support_subset (f := fun y => Q x y * ∫⁻ a, φ y a ∂π) (fun y hy => by
          simp only [Function.mem_support] at hy
          exact (PMF.mem_support_iff _ _).2 (left_ne_zero_of_mul hy))]
      exact tsum_congr fun y => lintegral_const_mul _ (hφ y)
    simp_rw [hper]
    change _ = ∑' y, ((WhiteoutG.run Q init t).bind Q) y * _
    simp_rw [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun x => ?_
    rw [ENNReal.tsum_mul_left]

end

theorem genLaw : GenLaw := by
  intro X C M A0 _ _ _ _ _ μ0 _ ν _ Rk _ x0 f n c0 init Q hx0m hx0 hfm hfc hQ hrep hrc t ht
  ext s hs
  rw [Measure.map_apply (hrep t) hs, PMF.toMeasure_apply _ hs]
  have k := genKey μ0 ν Rk x0 f n c0 init Q hx0m hx0 hfm hfc hQ hrep hrc t ht
    (fun x _ => s.indicator 1 x) (fun _ => measurable_const) (fun _ _ _ _ => rfl)
  have e1 : ∀ h, (replay n c0 x0 f t ⁻¹' s).indicator
      (1 : History (A0 × (Fin n → C)) (fun _ => M) t → ℝ≥0∞) h =
      s.indicator (1 : X → ℝ≥0∞) (replay n c0 x0 f t h) := by
    intro h
    by_cases hx : replay n c0 x0 f t h ∈ s
    · simp [Set.indicator, hx]
    · simp [Set.indicator, hx]
  have e2 : ∀ x, ∫⁻ _a : Fin n → C, s.indicator (1 : X → ℝ≥0∞) x ∂(Measure.pi fun _ => ν) =
      s.indicator 1 x := by
    intro x; rw [lintegral_const, measure_univ, mul_one]
  calc _ = ∫⁻ h, (replay n c0 x0 f t ⁻¹' s).indicator 1 h ∂(run (μ0.prod (Measure.pi fun _ : Fin n => ν))
        (fun t => Rk.comap (replay n c0 x0 f t) (hrep t)) t) := (lintegral_indicator_one (hrep t hs)).symm
    _ = ∑' x, WhiteoutG.run Q init t x * ∫⁻ _a : Fin n → C, s.indicator (1 : X → ℝ≥0∞) x
        ∂(Measure.pi fun _ => ν) := (lintegral_congr e1).trans k
    _ = _ := tsum_congr fun x => by
      rw [e2 x]
      by_cases hx : x ∈ s
      · simp [Set.indicator, hx]
      · simp [Set.indicator, hx]

end Mldsa.MoulinTracked.Gen
