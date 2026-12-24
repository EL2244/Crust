import MomentMatching.Proof.Damping
/-! # Pointwise bounds -/

section
namespace MomentMatching.Proof

theorem psiT_holds : PsiT := by
  intro α x hα hx
  have hτ : 0 ≤ max x 0 := le_max_right _ _
  have hL0 : 0 ≤ 1 + x := by linarith
  have hL1 : 1 + x ≤ 1 + max x 0 := by linarith [le_max_left x 0]
  have h := Renyi.taylor_pow hα hτ hL0 hL1
  have hE : 0 ≤ Real.exp (α * max x 0) := (Real.exp_pos _).le
  have hsq : 0 ≤ x ^ 2 := sq_nonneg x
  unfold Renyi.Psi
  have e : (1 + x - 1) = x := by ring
  rw [e] at h
  have : α * (α - 1) / 2 * Real.exp (α * max x 0) * x ^ 2 ≤ α ^ 2 / 2 * x ^ 2 * Real.exp (α * max x 0) := by
    have h1 : α * (α - 1) / 2 ≤ α ^ 2 / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg hE hsq)]
  rw [e]
  linarith

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Complex
namespace MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem uOf_Y (a : κ → ι → ℝ) (Y : ι → ℝ) (x : κ → ι → ℝ) (ξ : κ → ℝ) (i : κ) :
    uOf a Y x ξ i = muOf a Y i + uOf a 0 x ξ i := by
  simp only [uOf, muOf, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_div, zero_add]
  ring

noncomputable def sOf {S : Type} [Fintype S] (a : S → ι → ℝ) (i : S) : ℝ :=
  √(1 - (∑ k, a i k ^ 2) / Fintype.card S)

theorem sOf_le_one {S : Type} [Fintype S] [Nonempty S] (a : S → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (i : S) :
    sOf a i ≤ 1 := by
  unfold sOf
  rw [Real.sqrt_le_one]
  have : 0 ≤ (∑ k, a i k ^ 2) / Fintype.card S := by positivity
  linarith

theorem dist_u1 {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (a : S → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1)
    (i : S) : (cpl ι S).map (fun p => uOf a 0 p.1 p.2 i) = γ1.map (fun t => sOf a i * t) := by
  have hm : Measurable fun p : (S → ι → ℝ) × (S → ℝ) => uOf a 0 p.1 p.2 i := meas_uOf a 0 i
  have : IsProbabilityMeasure (cpl ι S) := by unfold cpl; infer_instance
  have := (Measure.isProbabilityMeasure_map_iff (μ := cpl ι S) hm.aemeasurable).2 inferInstance
  have := (Measure.isProbabilityMeasure_map_iff (μ := γ1) (f := fun t => sOf a i * t) (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop)),
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))]
  have hs : ∀ f : S → ℝ, ∑ j, (Pi.single i t : S → ℝ) j * f j = t * f i := fun f => by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  have e : ∀ p : (S → ι → ℝ) × (S → ℝ), exp ((t : ℂ) * (uOf a 0 p.1 p.2 i : ℂ) * I) =
      exp ((∑ j, (Pi.single i t : S → ℝ) j * uOf a 0 p.1 p.2 j : ℝ) * I) := by
    intro p; congr 1; rw [hs]; push_cast; ring
  simp_rw [e]
  rw [cfU a ha 0]
  have e2 : ∀ x : ℝ, exp ((t : ℂ) * ((sOf a i * x : ℝ) : ℂ) * I) = exp (((t * sOf a i : ℝ) : ℂ) * x * I) := by
    intro x; congr 1; push_cast; ring
  simp_rw [e2, cf1]
  have hmu : ∀ j, muOf a 0 j = 0 := fun j => by simp [muOf]
  simp only [hmu, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
  congr 2
  have hh : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos
  unfold qU sOf
  rw [mul_pow, Real.sq_sqrt (by
    have := ha i
    rw [sub_nonneg, div_le_one hh]
    have h1 : (1 : ℝ) ≤ Fintype.card S := by exact_mod_cast Fintype.card_pos
    linarith)]
  have e3 : ∀ k, ∑ j, (Pi.single i t : S → ℝ) j * a j k = t * a i k := fun k => hs (fun j => a j k)
  have e4 : ∑ j, (Pi.single i t : S → ℝ) j ^ 2 = t ^ 2 := by
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]; simp
  simp only [e3, e4, mul_pow, ← Finset.mul_sum]
  push_cast
  ring
def ext0 (G : ℝ → ℝ≥0∞) : ℝ → ℝ≥0∞ := fun t => G (max t 0)

theorem ext0_mono {G : ℝ → ℝ≥0∞} (hG : MonotoneOn G (Set.Ici 0)) : Monotone (ext0 G) := fun s t hst =>
  hG (Set.mem_Ici.2 (le_max_right _ _)) (Set.mem_Ici.2 (le_max_right _ _)) (max_le_max hst le_rfl)
theorem ext0_of_nonneg (G : ℝ → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) : ext0 G t = G t := by simp [ext0, ht]

theorem lint_u1 {S : Type} [Fintype S] [DecidableEq S] [Nonempty S] (a : S → ι → ℝ)
    (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (i : S) (G : ℝ → ℝ≥0∞) (hG : Monotone G) (c ρ : ℝ) (hρ : 0 ≤ ρ) :
    ∫⁻ p, G (c + ρ * |uOf a 0 p.1 p.2 i|) ∂cpl ι S ≤ ∫⁻ ξ, G (c + ρ * |ξ|) ∂γ1 := by
  have hm : Measurable fun p : (S → ι → ℝ) × (S → ℝ) => uOf a 0 p.1 p.2 i := meas_uOf a 0 i
  have hGm : Measurable G := hG.measurable
  have hf : Measurable fun x : ℝ => G (c + ρ * |x|) := hGm.comp (by fun_prop)
  rw [← lintegral_map hf hm, dist_u1 a ha i, lintegral_map hf (by fun_prop)]
  refine lintegral_mono fun t => hG ?_
  have h0 : 0 ≤ sOf a i := Real.sqrt_nonneg _
  have h1 := sOf_le_one a ha i
  rw [abs_mul, abs_of_nonneg h0]
  have : sOf a i * |t| ≤ |t| := by nlinarith [abs_nonneg t]
  nlinarith

theorem holder_r {α : Type} [MeasurableSpace α] (μ : Measure α) {S : Type} (s : Finset S) (hs : s.Nonempty)
    (X : S → α → ℝ≥0∞) (hX : ∀ i, Measurable (X i)) :
    ∫⁻ z, ∏ i ∈ s, X i z ∂μ ≤ ∏ i ∈ s, (∫⁻ z, X i z ^ s.card ∂μ) ^ (1 / (s.card : ℝ)) := by
  have hr : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have h := ENNReal.lintegral_prod_norm_pow_le (μ := μ) s (f := fun i z => X i z ^ s.card)
    (fun i _ => ((hX i).pow_const _).aemeasurable) (p := fun _ => 1 / (s.card : ℝ))
    (by rw [Finset.sum_const, nsmul_eq_mul]; field_simp) (fun _ _ => by positivity)
  refine le_trans (le_of_eq ?_) h
  refine lintegral_congr fun z => Finset.prod_congr rfl fun i _ => ?_
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]

theorem prod_const_root {S : Type} (s : Finset S) (hs : s.Nonempty) (M : ℝ≥0∞) :
    ∏ _i ∈ s, M ^ (1 / (s.card : ℝ)) = M := by
  have hr : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [Finset.prod_const, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne', ENNReal.rpow_one]

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory
namespace MomentMatching.Proof
set_option linter.unusedSectionVars false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem abs_muOf_le (a : κ → ι → ℝ) (Y : ι → ℝ) (y : ℝ) (hY : ∀ i, |∑ k, a i k * Y k| ≤ y) (i : κ) :
    |muOf a Y i| ≤ y / √(Fintype.card κ : ℝ) := by
  unfold muOf
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right (hY i) (Real.sqrt_nonneg _)

theorem point_two (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) [Nonempty κ] (δ : ℝ → ℝ)
    (Rbar : ℝ → ℝ≥0∞) (hRm : MonotoneOn Rbar (Set.Ici 0)) (hR : ∀ z, ENNReal.ofReal (1 + δ z) ≤ Rbar |z|)
    (y : ℝ) (hy : 0 ≤ y) (Y : ι → ℝ) (hY : ∀ i, |∑ k, a i k * Y k| ≤ y) :
    Fg a (prodE fun u => 1 + δ u) Y ≤ ∫⁻ ξ, Rbar (y / √(Fintype.card κ : ℝ) + |ξ|) ^ Fintype.card κ ∂γ1 := by
  set c := y / √(Fintype.card κ : ℝ)
  have hc : 0 ≤ c := by positivity
  set G := ext0 Rbar
  have hG : Monotone G := ext0_mono hRm
  unfold Fg prodE
  have step1 : ∀ p : (κ → ι → ℝ) × (κ → ℝ), ∏ i, ENNReal.ofReal (1 + δ (uOf a Y p.1 p.2 i)) ≤
      ∏ i, G (c + 1 * |uOf a 0 p.1 p.2 i|) := by
    intro p
    refine Finset.prod_le_prod' fun i _ => (hR _).trans ?_
    rw [← ext0_of_nonneg Rbar (abs_nonneg _)]
    refine hG ?_
    rw [uOf_Y, one_mul]
    refine (abs_add_le _ _).trans (add_le_add (abs_muOf_le a Y y hY i) le_rfl)
  refine (lintegral_mono step1).trans ?_
  have hX : ∀ i, Measurable fun p : (κ → ι → ℝ) × (κ → ℝ) => G (c + 1 * |uOf a 0 p.1 p.2 i|) :=
    fun i => hG.measurable.comp (by have := meas_uOf a 0 i; fun_prop)
  refine (holder_r (cpl ι κ) Finset.univ Finset.univ_nonempty _ hX).trans ?_
  have hGh : Monotone fun t => G t ^ (Finset.univ : Finset κ).card := fun s t hst => pow_le_pow_left' (hG hst) _
  calc ∏ i, (∫⁻ p, G (c + 1 * |uOf a 0 p.1 p.2 i|) ^ (Finset.univ : Finset κ).card ∂cpl ι κ) ^
        (1 / ((Finset.univ : Finset κ).card : ℝ))
      ≤ ∏ _i : κ, (∫⁻ ξ, G (c + 1 * |ξ|) ^ (Finset.univ : Finset κ).card ∂γ1) ^
          (1 / ((Finset.univ : Finset κ).card : ℝ)) :=
        Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow
          (lint_u1 a ha i (fun t => G t ^ (Finset.univ : Finset κ).card) hGh c 1 zero_le_one) (by positivity)
    _ = ∫⁻ ξ, G (c + 1 * |ξ|) ^ (Finset.univ : Finset κ).card ∂γ1 :=
        prod_const_root Finset.univ Finset.univ_nonempty _
    _ = _ := by
        rw [Finset.card_univ]
        refine lintegral_congr fun ξ => ?_
        simp only [G]
        rw [one_mul, ext0_of_nonneg Rbar (by positivity)]

theorem point_EJ (a : κ → ι → ℝ) (ha : ∀ i, ∑ k, a i k ^ 2 ≤ 1) (δ : ℝ → ℝ) (hδ : Measurable δ) (hb : ExpB δ)
    (Dbar : ℕ → ℝ → ℝ≥0∞) (hDm : ∀ r, MonotoneOn (Dbar r) (Set.Ici 0))
    (hD : ∀ r ∈ Finset.Icc 1 (Fintype.card κ), ∀ z : ℝ,
      ENNReal.ofReal |∫ ξ, δ (z + √(1 - (r : ℝ) / Fintype.card κ) * ξ) ∂γ1| ≤ Dbar r |z|)
    (y : ℝ) (hy : 0 ≤ y) (Y : ι → ℝ) (hY : ∀ i, |∑ k, a i k * Y k| ≤ y) (J : Finset κ) (hJ : J.Nonempty) :
    ENNReal.ofReal |∫ p, ∏ i ∈ J, δ (uOf a Y p.1 p.2 i) ∂cpl ι κ| ≤
      ∫⁻ ξ, Dbar J.card (y / √(Fintype.card κ : ℝ) + ρr (Fintype.card κ) J.card * |ξ|) ^ J.card ∂γ1 := by
  have : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
  obtain ⟨K, k, hK, hk, h⟩ := expB_nonneg hb
  set r := J.card
  set ρ := rhoJ κ J
  set c := y / √(Fintype.card κ : ℝ)
  have hc : 0 ≤ c := by positivity
  have hρ0 : 0 ≤ ρ := rhoJ_nonneg J
  set G := ext0 (Dbar r)
  have hG : Monotone G := ext0_mono (hDm r)
  have hrI : r ∈ Finset.Icc 1 (Fintype.card κ) :=
    Finset.mem_Icc.2 ⟨hJ.card_pos, Finset.card_le_univ J⟩
  rw [EJ_eq a ha J hJ Y (fun _ => δ) K k hk (fun _ => h) fun _ => hδ]
  have hJm : ∀ i : J, ∑ k, aJ a J i k ^ 2 ≤ 1 := fun i => ha i.1
  refine (le_of_eq_of_le (Real.enorm_eq_ofReal_abs _).symm (enorm_integral_le_lintegral_enorm _)).trans ?_
  have step1 : ∀ q : (J → ι → ℝ) × (J → ℝ),
      ‖∏ i : J, Sg ρ δ (muOf a Y i + ρ * wJ a J q i)‖ₑ ≤ ∏ i : J, G (c + ρ * |uOf (aJ a J) 0 q.1 q.2 i|) := by
    intro q
    rw [Real.enorm_eq_ofReal_abs, Finset.abs_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => abs_nonneg _)]
    refine Finset.prod_le_prod' fun i _ => ?_
    have hSg : Sg ρ δ (muOf a Y i + ρ * wJ a J q i) =
        ∫ ξ, δ ((muOf a Y i + ρ * wJ a J q i) + √(1 - (r : ℝ) / Fintype.card κ) * ξ) ∂γ1 := by
      unfold Sg; rw [show ρ ^ 2 = (r : ℝ) / Fintype.card κ from rhoJ_sq J]
    rw [hSg]
    refine (hD r hrI _).trans ?_
    rw [← ext0_of_nonneg (Dbar r) (abs_nonneg _)]
    refine hG ?_
    refine (abs_add_le _ _).trans (add_le_add (abs_muOf_le a Y y hY i) ?_)
    rw [abs_mul, abs_of_nonneg hρ0]; rfl
  refine (lintegral_mono step1).trans ?_
  have hX : ∀ i : J, Measurable fun q : (J → ι → ℝ) × (J → ℝ) => G (c + ρ * |uOf (aJ a J) 0 q.1 q.2 i|) :=
    fun i => hG.measurable.comp (by have := meas_uOf (aJ a J) 0 i; fun_prop)
  refine (holder_r (cpl ι J) Finset.univ Finset.univ_nonempty _ hX).trans ?_
  have hGr : Monotone fun t => G t ^ (Finset.univ : Finset J).card := fun s t hst => pow_le_pow_left' (hG hst) _
  calc ∏ i : J, (∫⁻ q, G (c + ρ * |uOf (aJ a J) 0 q.1 q.2 i|) ^ (Finset.univ : Finset J).card ∂cpl ι J) ^
        (1 / ((Finset.univ : Finset J).card : ℝ))
      ≤ ∏ _i : J, (∫⁻ ξ, G (c + ρ * |ξ|) ^ (Finset.univ : Finset J).card ∂γ1) ^
          (1 / ((Finset.univ : Finset J).card : ℝ)) :=
        Finset.prod_le_prod' fun i _ => ENNReal.rpow_le_rpow
          (lint_u1 (aJ a J) hJm i (fun t => G t ^ (Finset.univ : Finset J).card) hGr c ρ hρ0) (by positivity)
    _ = ∫⁻ ξ, G (c + ρ * |ξ|) ^ (Finset.univ : Finset J).card ∂γ1 :=
        prod_const_root Finset.univ Finset.univ_nonempty _
    _ = _ := by
        rw [Finset.card_univ, Fintype.card_coe]
        refine lintegral_congr fun ξ => ?_
        simp only [G]
        rw [ext0_of_nonneg (Dbar r) (by positivity)]
        rfl

theorem pointE_holds : PointE := by
  intro ι κ _ _ _ _ a δ Dbar Rbar y Y hκ ha hδ hb hm1 hDm hRm hD hR hy hY
  refine ⟨?_, point_two a ha δ Rbar hRm hR y hy Y hY⟩
  rw [F_sub_one a ha δ hδ hb Y]
  refine (ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)).trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _), ← sum_nonempty_card]
  refine Finset.sum_le_sum fun J hJ => ?_
  exact point_EJ a ha δ hδ hb Dbar hDm hD y hy Y hY J
    (Finset.nonempty_iff_ne_empty.2 (Finset.ne_of_mem_erase hJ))

end MomentMatching.Proof
end

section
open scoped ENNReal BigOperators
open MeasureTheory
namespace MomentMatching.Proof

theorem expB_Rf (B p : ℝ) (hp : 0 < p) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ExpB fun u => Rf B p f u - 1 := by
  refine ⟨1 / p + 1, |B|, fun u => ?_⟩
  unfold Rf
  have hE : Real.exp (B * u - B ^ 2 / 2) ≤ Real.exp (|B| * |u|) := by
    refine Real.exp_le_exp.2 ?_
    have : B * u ≤ |B| * |u| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith [sq_nonneg B]
  have h1 : 1 ≤ Real.exp (|B| * |u|) := Real.one_le_exp (by positivity)
  have h0 : 0 ≤ f (u - B) * Real.exp (B * u - B ^ 2 / 2) / p := by
    have := (hf (u - B)).1; positivity
  have h2 : f (u - B) * Real.exp (B * u - B ^ 2 / 2) / p ≤ Real.exp (|B| * |u|) / p := by
    refine div_le_div_of_nonneg_right ?_ hp.le
    calc f (u - B) * Real.exp (B * u - B ^ 2 / 2) ≤ 1 * Real.exp (|B| * |u|) :=
          mul_le_mul (hf _).2 hE (Real.exp_pos _).le zero_le_one
      _ = _ := one_mul _
  show |f (u - B) * Real.exp (B * u - B ^ 2 / 2) / p - 1| ≤ (1 / p + 1) * Real.exp (|B| * |u|)
  rw [abs_le]
  have hpe : 0 ≤ 1 / p * Real.exp (|B| * |u|) := by positivity
  constructor
  · nlinarith
  · have : Real.exp (|B| * |u|) / p = 1 / p * Real.exp (|B| * |u|) := by ring
    nlinarith

end MomentMatching.Proof
end
