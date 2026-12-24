import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
import Ml87.Glaze.JointTest.Proof.NonceMix
import Ml87.Glaze.Common.Tools.Renyi
import Ml87.Glaze.Common.Ladder.Proof.InterleaveBase
-- A copy of `Glaze.Centred.Game.Proof.Fixed.Tools` at the constants of ML-DSA-87.
/-! # A bijection from two injections, a moment of second order, and the chain rule through a real draw -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open MeasureTheory Function Classical JointTest JointTest.Proof Real Set
open scoped ENNReal

theorem swaps : Swaps := by
  intro X _ T A C mA mC hA hC
  let A₁ := ⋃ k, (T ∘ T)^[k] '' (A \ T '' C)
  have im {s : Set X} (h : MeasurableSet s) : MeasurableSet (T '' s) := T.measurableEmbedding.measurableSet_image' h
  have m₁ : MeasurableSet A₁ := .iUnion fun k => by
    induction k with
    | zero => simpa using mA.diff (im mC)
    | succ k ih => rw [iterate_succ', image_comp, image_comp]; exact im (im ih)
  have sub : A₁ ⊆ A := iUnion_subset fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ', image_comp, image_comp]; exact (image_mono ((image_mono ih).trans hA)).trans hC
  have key (c) (hc : c ∈ C) : T c ∈ A₁ ↔ c ∈ T '' A₁ := by
    constructor
    · rintro h
      obtain ⟨k, y, hy, e⟩ := mem_iUnion.1 h
      cases k with
      | zero => exact absurd ⟨c, hc, e.symm⟩ hy.2
      | succ k =>
        rw [iterate_succ_apply'] at e
        exact ⟨_, mem_iUnion.2 ⟨k, y, hy, rfl⟩, T.injective e⟩
    · rintro ⟨_, h, rfl⟩
      obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨k + 1, y, hy, iterate_succ_apply' ..⟩
  refine ⟨A₁, C \ T '' A₁, m₁, mC.diff (im m₁), Subset.antisymm (fun x hx => ?_) (union_subset sub ((image_mono sdiff_subset).trans hC)),
    disjoint_left.2 fun x hx ⟨c, hc, e⟩ => hc.2 ((key c hc.1).1 (e ▸ hx)), (union_sdiff_cancel ((image_mono sub).trans hA)).symm,
    disjoint_sdiff_right⟩
  by_cases h : x ∈ A₁
  · exact .inl h
  · by_cases g : x ∈ T '' C
    · obtain ⟨c, hc, rfl⟩ := g
      exact .inr ⟨c, ⟨hc, fun q => h ((key c hc).2 q)⟩, rfl⟩
    · exact (h (mem_iUnion.2 ⟨0, x, ⟨hx, g⟩, rfl⟩)).elim

theorem pow_second {b η : ℝ} (h : |b| ≤ η) (small : η ≤ 2⁻¹ ^ 30) :
    (1 + b) ^ (16384 : ℝ) ≤ 1 + 16384 * b + 1.001 * (16383 * 8192) * η ^ 2 := by
  have η0 := (abs_nonneg b).trans h
  have s : η ≤ 1 / 10 ^ 9 := small.trans (by norm_num)
  have t : |16384 * b| ≤ 16384 * η := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16384)]; gcongr
  have e := (abs_le.1 (exp_bound (x := 16384 * b) (t.trans (by linarith)) (n := 3) (by norm_num))).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty] at e
  have c : |16384 * b| ^ 3 ≤ (16384 * η) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) t 3
  have d : b ^ 2 ≤ η ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  refine le_trans (b := exp (16384 * b)) (by
    rw [mul_comm, exp_mul]
    exact rpow_le_rpow (by linarith [(abs_le.1 h).1]) (by linarith [add_one_le_exp b]) (by norm_num)) ?_
  generalize exp (16384 * b) = E at e
  generalize |16384 * b| ^ 3 = q at e c
  have k := mul_le_mul_of_nonneg_left s (sq_nonneg η)
  norm_num [Nat.factorial] at e
  nlinarith [sq_nonneg η]

theorem second : Second := by
  intro X _ μ ν _ η p mη hη p0 tot two
  have : IsFiniteMeasure ν := ⟨tot.trans_lt ENNReal.ofReal_lt_top⟩
  have ac : ν ≪ μ := .mk fun t ht z => le_antisymm ((two t ht).2.trans_eq (by rw [Measure.restrict_eq_zero.2 z, lintegral_zero_measure])) zero_le
  have mu : Measurable fun x => ENNReal.ofReal (1 + η x) := by fun_prop
  have ml : Measurable fun x => ENNReal.ofReal (1 - η x) := by fun_prop
  have m0 := Measure.measurable_rnDeriv ν μ
  have up : ν.rnDeriv μ ≤ᵐ[μ] fun x => .ofReal (1 + η x) := ae_le_of_forall_setLIntegral_le_of_sigmaFinite m0 fun t ht _ => by
    rw [Measure.setLIntegral_rnDeriv ac]; exact (two t ht).2
  have lo : (fun x => ENNReal.ofReal (1 - η x)) ≤ᵐ[μ] ν.rnDeriv μ := ae_le_of_forall_setLIntegral_le_of_sigmaFinite ml fun t ht _ => by
    rw [Measure.setLIntegral_rnDeriv ac]; exact (two t ht).1
  let f x := min (ν.rnDeriv μ x) (.ofReal (1 + η x))
  have mf : Measurable f := m0.min mu
  have same : f =ᵐ[μ] ν.rnDeriv μ := up.mono fun x hx => min_eq_left hx
  have rep (t) : ν t = ∫⁻ x in t, f x ∂μ := by
    rw [lintegral_congr_ae (ae_restrict_of_ae same), Measure.setLIntegral_rnDeriv ac]
  refine ⟨f, mf, fun x => min_le_right .., fun t _ => rep t, ?_⟩
  set c : ℝ := 1.001 * (16383 * 8192)
  have pt : ∀ᵐ x ∂μ, f x ^ (16384 : ℝ) + .ofReal 16384 ≤ .ofReal (1 + c * η x ^ 2) + .ofReal 16384 * f x := by
    filter_upwards [lo, same] with x l s
    obtain ⟨η0, η1⟩ := hη x
    have s1 : η x ≤ 1 := η1.trans (by norm_num)
    have top : f x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_right ..)
    have u : (f x).toReal ≤ 1 + η x := ENNReal.toReal_le_of_le_ofReal (by linarith) (min_le_right ..)
    have l : 1 - η x ≤ (f x).toReal := (ENNReal.ofReal_le_iff_le_toReal top).1 (l.trans s.ge)
    have := pow_second (b := (f x).toReal - 1) (abs_le.2 ⟨by linarith, by linarith⟩) η1
    rw [add_sub_cancel] at this
    rw [← ENNReal.ofReal_toReal top, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((add_le_add_left this _).trans_eq (by simp only [c]; ring))
  have int : Integrable (fun x => η x ^ 2) μ := .of_bound (mη.pow_const 2).aestronglyMeasurable 1 (.of_forall fun x => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hη x).1 ((hη x).2.trans (by norm_num)))
  have i0 : 0 ≤ ∫ x, η x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have all := lintegral_mono_ae pt
  rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (mf.const_mul _), lintegral_const_mul _ mf, lintegral_const, measure_univ,
    mul_one, ← setLIntegral_univ f, ← rep, ← ofReal_integral_eq_lintegral_ofReal (f := fun x => 1 + c * η x ^ 2) ((integrable_const 1).add (int.const_mul c))
      (.of_forall fun x => by positivity), integral_add (integrable_const 1) (int.const_mul c), integral_const_mul, integral_const] at all
  replace all := all.trans (add_le_add_right (mul_le_mul_right tot _) _)
  rw [← ENNReal.ofReal_mul (by norm_num), mul_add, mul_one, ENNReal.ofReal_add (p := 16384) (by norm_num) (by positivity), add_comm (ENNReal.ofReal 16384),
    ← add_assoc, ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add (by simp; positivity) (by positivity)] at all
  refine all.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ (add_one_le_exp _)))
  simp only [probReal_univ, smul_eq_mul, c]
  nlinarith

theorem rpow_lintegral_le {X : Type} [MeasurableSpace X] {a : ℝ} (ha : 1 < a) (ν : Measure X) [IsProbabilityMeasure ν] {f : X → ℝ≥0∞}
    (hf : Measurable f) (top : ∀ᵐ x ∂ν, f x ≠ ⊤) : (∫⁻ x, f x ∂ν) ^ (1 - a) ≤ ∫⁻ x, f x ^ (1 - a) ∂ν := by
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  by_cases t : ∫⁻ x, f x ^ (1 - a) ∂ν = ⊤
  · rw [t]; exact le_top
  have nz : ∀ᵐ x ∂ν, f x ≠ 0 := (ae_lt_top (hf.pow_const _) t).mono fun x hx z => by
    rw [z, ENNReal.zero_rpow_of_neg (by linarith)] at hx; exact hx.false
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (Real.HolderConjugate.conjExponent ha)
    (f := fun x => f x ^ ((1 - a) / a)) (g := fun x => f x ^ ((a - 1) / a)) (hf.pow_const _).aemeasurable (hf.pow_const _).aemeasurable
  rw [lintegral_congr_ae (g := fun _ => 1) ((nz.and top).mono fun x hx => by
    rw [Pi.mul_apply, ← ENNReal.rpow_add _ _ hx.1 hx.2, ← add_div, sub_add_sub_cancel, sub_self, zero_div, ENNReal.rpow_zero]),
    lintegral_const, measure_univ, mul_one] at h
  simp only [← ENNReal.rpow_mul, Real.conjExponent, div_mul_cancel₀ _ a0.ne', one_div_div,
    show (a - 1) / a * (a / (a - 1)) = 1 by field_simp, ENNReal.rpow_one] at h
  have k := ENNReal.rpow_le_rpow h a0.le
  rw [ENNReal.one_rpow, ENNReal.mul_rpow_of_nonneg _ _ a0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, one_div_mul_cancel a0.ne',
    ENNReal.rpow_one, div_mul_cancel₀ _ a0.ne'] at k
  rw [← neg_sub, ENNReal.rpow_neg, neg_sub]
  rw [← mul_one (_)⁻¹]
  refine (mul_le_mul_right k _).trans ?_
  rw [mul_left_comm]; exact mul_le_of_le_one_right' (ENNReal.inv_mul_le_one _)

theorem Behind.lintegral_le {S X : Type} [MeasurableSpace X] {law : PMF S} {behind : S → Measure X} {μ : Measure X} {f : X → ℝ≥0∞}
    (h : Behind law behind μ f) {g : X → ℝ≥0∞} (hg : Measurable g) :
    mean law (fun s => ∫⁻ x, g x ∂behind s) ≤ ∫⁻ x, f x * g x ∂μ := by
  have le : (Measure.sum fun s => law s • behind s) ≤ μ.withDensity f := Measure.le_iff.2 fun t ht => by
    rw [Measure.sum_apply _ ht, withDensity_apply _ ht]; exact h.2.2 t ht
  have := lintegral_mono' (f := g) le le_rfl
  rwa [lintegral_sum_measure, funext fun s => lintegral_smul_measure (law s) g, lintegral_withDensity_eq_lintegral_mul _ h.2.1 hg] at this

theorem chains : Chains := by
  intro S X β _ _ _ a law behind μ _ f k' k m ha h hk hm near
  have a0 : 0 < a := by linarith
  have a1 : 0 < a - 1 := by linarith
  have mf := h.2.1
  have := h.1
  have pos (s) (hs : law s ≠ 0) : ∀ᵐ x ∂behind s, f x ≠ 0 := by
    have z := h.2.2 _ (mf (measurableSet_singleton 0))
    rw [setLIntegral_congr_fun (g := fun _ => 0) (mf (measurableSet_singleton 0)) fun _ hx => hx, lintegral_zero] at z
    have := (ENNReal.le_tsum s).trans z
    rw [nonpos_iff_eq_zero, mul_eq_zero] at this
    exact measure_eq_zero_iff_ae_notMem.1 (this.resolve_left hs)
  let w (s b x) := k' s b ^ a * k x b ^ (1 - a) * f x ^ (a - 1)
  have mw (s b) : Measurable (w s b) := (((hk b).pow_const _).const_mul _).mul (mf.pow_const _)
  have one (b) : (law.bind k') b ^ a * mix μ k b ^ (1 - a) ≤ mean law fun s => ∫⁻ x, w s b x ∂behind s := by
    let y s := ∫⁻ x, k x b * (f x)⁻¹ ∂behind s
    have sum : mean law y ≤ mix μ k b := by
      rw [mix_apply μ hk]
      refine (h.lintegral_le ((hk b).mul mf.inv)).trans (lintegral_mono fun x => ?_)
      rw [Pi.mul_apply, Pi.inv_apply, mul_left_comm]; exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)
    have jen (s) (hs : law s ≠ 0) : k' s b ^ a * y s ^ (1 - a) ≤ ∫⁻ x, w s b x ∂behind s := by
      refine (mul_le_mul_right (rpow_lintegral_le ha _ ((hk b).mul mf.inv) ((pos s hs).mono fun x hx =>
        ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.inv_ne_top.2 hx))) _).trans ?_
      rw [← lintegral_const_mul _ (((hk b).mul mf.inv).pow_const _)]
      refine lintegral_mono_ae ((pos s hs).mono fun x hx => le_of_eq ?_)
      simp only [w, Pi.mul_apply, Pi.inv_apply]
      rw [ENNReal.mul_rpow_of_ne_top (PMF.apply_ne_top _ _) (ENNReal.inv_ne_top.2 hx), ENNReal.inv_rpow, ← ENNReal.rpow_neg, neg_sub, mul_assoc]
    by_cases t : (mean law fun s => ∫⁻ x, w s b x ∂behind s) = ⊤
    · rw [t]; exact le_top
    have H := Ladder.Inter.holder ha (x := fun s => law s * k' s b) (k := fun s => law s * ∫⁻ x, w s b x ∂behind s)
      (y := fun s => law s * y s) fun s => by
        by_cases z : law s * k' s b = 0
        · rw [z, ENNReal.zero_rpow_of_pos a0]; exact zero_le
        obtain ⟨z1, z2⟩ := mul_ne_zero_iff.1 z
        have fin : ∫⁻ x, w s b x ∂behind s ≠ ⊤ := fun e => ne_top_of_le_ne_top t (ENNReal.le_tsum s) (by beta_reduce; rw [e, ENNReal.mul_top z1])
        have y0 : y s ≠ 0 := fun e => ne_top_of_le_ne_top fin (jen s z1) (by
          rw [e, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 z2) (PMF.apply_ne_top _ _)).ne'])
        have yt : y s ≠ ⊤ := fun e => ne_top_of_le_ne_top (PMF.apply_ne_top _ _) ((ENNReal.le_tsum s).trans sum) (by rw [e, ENNReal.mul_top z1])
        refine le_trans (le_of_eq ?_) (mul_le_mul_left (mul_le_mul_right (jen s z1) _) _)
        rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ENNReal.mul_rpow_of_nonneg _ _ a1.le, mul_mul_mul_comm, mul_assoc (k' s b ^ a),
          ← ENNReal.rpow_add _ _ y0 yt, sub_add_sub_cancel, sub_self, ENNReal.rpow_zero, mul_one]
        congr 1
        nth_rw 2 [← ENNReal.rpow_one (law s)]
        rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one a1.le, add_sub_cancel]
    replace H := H.trans (mul_le_mul_right (ENNReal.rpow_le_rpow sum a1.le) _)
    rw [PMF.bind_apply, ← neg_sub, ENNReal.rpow_neg, ← div_eq_mul_inv]
    exact ENNReal.div_le_of_le_mul H
  rw [renyi_eq_sum]
  refine (ENNReal.tsum_le_tsum one).trans ?_
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine le_trans (ENNReal.tsum_le_tsum fun s => ?_) ((h.lintegral_le ((mf.pow_const (a - 1)).mul hm)).trans_eq (lintegral_congr fun x => ?_))
  · rw [ENNReal.tsum_mul_left, ← lintegral_tsum fun b => (mw s b).aemeasurable]
    by_cases z : law s = 0
    · simp [z]
    refine mul_le_mul_right (lintegral_mono_ae ((near s z).mono fun x hx => ?_)) _
    simp only [w]
    rw [ENNReal.tsum_mul_right, ← renyi_eq_sum, mul_comm]
    exact mul_le_mul_right hx _
  · rw [Pi.mul_apply, ← mul_assoc]
    nth_rw 1 [← ENNReal.rpow_one (f x)]
    rw [← ENNReal.rpow_add_of_nonneg _ _ zero_le_one a1.le, add_sub_cancel]

end Glaze.Game.Fixed
