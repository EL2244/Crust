import Rime.Proof.Lemmas.Hints.Round
import Rime.Proof.Lemmas.Hints.SmoothP
/-! # Smoothing: sums of Gaussians over cosets -/

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Hints

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- The dual of the lattice of integer vectors that the map sends to 0. -/
def dualLat (Abar : (ι → ℤ) →+ G) : Set (ι → ℝ) :=
  {ξ | ∀ x, Abar x = 0 → ∃ n : ℤ, ∑ i, (x i : ℝ) * ξ i = n}

/-- The sum of ghat over the points of the dual lattice off zero. -/
noncomputable def eps (Abar : (ι → ℤ) →+ G) (s : ι → ℝ) : ℝ≥0∞ :=
  ∑' ξ : {ξ : ι → ℝ // ξ ∈ dualLat Abar ∧ ξ ≠ 0}, ENNReal.ofReal (ghat s ξ)

noncomputable def xi (Abar : (ι → ℤ) →+ G) (χ : AddChar G ℂ) (i : ι) : ℝ :=
  Complex.arg (χ (Abar (Pi.single i 1))) / (2 * π)

lemma ee_xi (Abar : (ι → ℤ) →+ G) (χ : AddChar G ℂ) (i : ι) :
    ee (xi Abar χ i) = χ (Abar (Pi.single i 1)) := by
  have h := Complex.norm_mul_exp_arg_mul_I (χ (Abar (Pi.single i 1)))
  rw [AddChar.norm_apply, Complex.ofReal_one, one_mul] at h
  rw [← h]; unfold ee xi
  congr 3
  have := Real.pi_pos
  field_simp

lemma addChar_sum (χ : AddChar G ℂ) (t : Finset ι) (g : ι → G) :
    χ (∑ i ∈ t, g i) = ∏ i ∈ t, χ (g i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma chi_eq (Abar : (ι → ℤ) →+ G) (χ : AddChar G ℂ) (z : ι → ℤ) :
    χ (Abar z) = ee (∑ i, z i * xi Abar χ i) := by
  have hz : z = ∑ i, z i • (Pi.single i 1 : ι → ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hz, map_sum, addChar_sum]
  rw [ee_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zsmul, AddChar.map_zsmul_eq_zpow, ee_int_mul, ee_xi]

lemma xi_zero (Abar : (ι → ℤ) →+ G) (i : ι) : xi Abar 0 i = 0 := by simp [xi]

noncomputable def toDual (Abar : (ι → ℤ) →+ G) (t : AddChar G ℂ × (ι → ℤ)) : ι → ℝ :=
  fun i => t.2 i + xi Abar t.1 i

lemma ee_toDual (Abar : (ι → ℤ) →+ G) (t : AddChar G ℂ × (ι → ℤ)) (z : ι → ℤ) :
    ee (∑ i, z i * toDual Abar t i) = t.1 (Abar z) := by
  have : ∑ i, (z i : ℝ) * toDual Abar t i =
      ((∑ i, z i * t.2 i : ℤ) : ℝ) + ∑ i, z i * xi Abar t.1 i := by
    unfold toDual; push_cast
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, ee_add, ee_int, one_mul, chi_eq]

lemma toDual_mem (Abar : (ι → ℤ) →+ G) (t : AddChar G ℂ × (ι → ℤ)) :
    toDual Abar t ∈ dualLat Abar := fun x hx => by
  rw [← ee_eq_one_iff, ee_toDual, hx, AddChar.map_zero_eq_one]

lemma toDual_zero (Abar : (ι → ℤ) →+ G) : toDual Abar (0, 0) = 0 := by
  ext i; simp [toDual, xi_zero]

lemma toDual_injective {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) :
    Function.Injective (toDual Abar) := by
  rintro ⟨χ, k⟩ ⟨χ', k'⟩ h
  have hχ : χ = χ' := by
    ext g
    obtain ⟨z, rfl⟩ := hA g
    have h1 := ee_toDual Abar (χ, k) z
    rw [h, ee_toDual] at h1
    exact h1.symm
  subst hχ
  congr 1
  ext i
  have := congrFun h i
  simp only [toDual, add_left_inj] at this
  exact_mod_cast this

lemma toDual_surj {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) {ξ : ι → ℝ}
    (hξ : ξ ∈ dualLat Abar) : ∃ t, toDual Abar t = ξ := by
  have key : ∀ x y : ι → ℤ, Abar x = Abar y → ee (∑ i, x i * ξ i) = ee (∑ i, y i * ξ i) := by
    intro x y h
    obtain ⟨n, hn⟩ := hξ (x - y) (by rw [map_sub, h, sub_self])
    have : ∑ i, (x i : ℝ) * ξ i = n + ∑ i, (y i : ℝ) * ξ i := by
      rw [← hn, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; push_cast; ring
    rw [this, ee_add, ee_int, one_mul]
  let σ := Function.surjInv hA
  have hσ : ∀ g, Abar (σ g) = g := Function.surjInv_eq hA
  let χ : AddChar G ℂ :=
    { toFun := fun g => ee (∑ i, σ g i * ξ i)
      map_zero_eq_one' := by
        rw [key (σ 0) 0 (by rw [hσ, map_zero])]; simp
      map_add_eq_mul' := fun g g' => by
        rw [key (σ (g + g')) (σ g + σ g') (by rw [map_add, hσ, hσ, hσ]), ← ee_add,
          ← Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; push_cast; ring }
  have hi : ∀ i, ∃ n : ℤ, ξ i - xi Abar χ i = n := by
    intro i
    rw [← ee_eq_one_iff]
    have h1 : ee (xi Abar χ i) = ee (ξ i) := by
      rw [ee_xi]
      change ee (∑ j, σ (Abar (Pi.single i 1)) j * ξ j) = _
      rw [key _ (Pi.single i 1) (hσ _)]
      congr 1
      simp [Pi.single_apply]
    have h2 := ee_add (ξ i - xi Abar χ i) (xi Abar χ i)
    rw [sub_add_cancel, h1] at h2
    have h3 : ee (ξ i) ≠ 0 := by rw [← norm_ne_zero_iff, norm_ee]; exact one_ne_zero
    exact (mul_right_cancel₀ h3 (by rw [← h2, one_mul])).symm
  choose k hk using hi
  exact ⟨(χ, k), by ext i; simp only [toDual]; rw [← hk]; ring⟩

lemma eps_eq_indicator (Abar : (ι → ℤ) →+ G) (s : ι → ℝ) :
    eps Abar s = ∑' ξ : ι → ℝ, Set.indicator {ξ | ξ ∈ dualLat Abar ∧ ξ ≠ 0}
      (fun ξ => ENNReal.ofReal (ghat s ξ)) ξ :=
  tsum_subtype {ξ | ξ ∈ dualLat Abar ∧ ξ ≠ 0} (fun ξ => ENNReal.ofReal (ghat s ξ))

theorem eps_eq_chars {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) (s : ι → ℝ) :
    eps Abar s = ∑' t : AddChar G ℂ × (ι → ℤ),
      if t = (0, 0) then 0 else ENNReal.ofReal (ghat s (toDual Abar t)) := by
  rw [eps_eq_indicator, ← (toDual_injective hA).tsum_eq]
  · refine tsum_congr fun t => ?_
    by_cases ht : t = (0, 0)
    · rw [if_pos ht, ht, toDual_zero, Set.indicator_of_notMem (by simp)]
    · rw [if_neg ht, Set.indicator_of_mem]
      exact ⟨toDual_mem Abar t, fun h => ht (toDual_injective hA (h.trans (toDual_zero Abar).symm))⟩
  · intro ξ hξ
    exact toDual_surj hA (Set.mem_of_indicator_ne_zero hξ).1

noncomputable def cosetSum (Abar : (ι → ℤ) →+ G) (s u : ι → ℝ) (om : G) : ℝ :=
  ∑' z : ι → ℤ, if Abar z = om then phi s (fun i => z i - u i) else 0

lemma summable_coset (Abar : (ι → ℤ) →+ G) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (u : ι → ℝ) (om : G) :
    Summable fun z : ι → ℤ => if Abar z = om then phi s (fun i => z i - u i) else 0 :=
  Summable.of_nonneg_of_le (fun z => by split_ifs; exacts [(phi_pos hs _).le, le_rfl])
    (fun z => by split_ifs; exacts [le_rfl, (phi_pos hs _).le]) (summable_phi hs u)

theorem cosetSum_diag {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : eps Abar s ≤ ENNReal.ofReal ε) (u : ι → ℝ)
    (om : G) : |Fintype.card G * cosetSum Abar s u om - 1| ≤ ε := by
  let a : AddChar G ℂ → (ι → ℤ) → ℂ := fun χ k =>
    χ (-om) * ((ghat s (toDual Abar (χ, k)) : ℂ) * ee (∑ i, u i * toDual Abar (χ, k) i))
  have hna : ∀ χ k, ‖a χ k‖ = ghat s (toDual Abar (χ, k)) := fun χ k => by
    simp only [a, norm_mul, AddChar.norm_apply, norm_ee, one_mul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (ghat_pos _ _)]
  have hsa : ∀ χ, Summable (a χ) := fun χ => by
    refine Summable.of_norm ?_
    simp only [hna]; exact summable_ghat hs (xi Abar χ)
  have hsφ : ∀ χ : AddChar G ℂ, Summable fun z : ι → ℤ =>
      (phi s (fun i => z i - u i) : ℂ) * χ (Abar z - om) := fun χ => by
    refine Summable.of_norm ?_
    simp only [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (phi_pos hs _)]
    exact summable_phi hs u
  have h1 : ((Fintype.card G * cosetSum Abar s u om : ℝ) : ℂ) = ∑ χ, ∑' k, a χ k := by
    have e1 : ∀ χ : AddChar G ℂ, ∑' k, a χ k =
        ∑' z : ι → ℤ, (phi s (fun i => z i - u i) : ℂ) * χ (Abar z - om) := fun χ => by
      have := poisson_pi hs u (xi Abar χ)
      simp only [a, toDual]
      rw [tsum_mul_left]
      erw [← this]
      rw [← tsum_mul_left]
      refine tsum_congr fun z => ?_
      rw [← chi_eq, sub_eq_add_neg (Abar z), AddChar.map_add_eq_mul]; ring
    simp only [e1]
    rw [← Summable.tsum_finsetSum fun χ _ => hsφ χ, cosetSum, Complex.ofReal_mul,
      Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite]
    by_cases hz : Abar z = om
    · simp [hz, mul_comm]
    · simp [hz, sub_eq_zero]
  let b : AddChar G ℂ → (ι → ℤ) → ℂ := fun χ k => if (χ, k) = (0, 0) then 0 else a χ k
  have h2 : ∀ χ, ∑' k, a χ k = (if χ = 0 then 1 else 0) + ∑' k, b χ k := fun χ => by
    by_cases hχ : χ = 0
    · subst hχ
      rw [if_pos rfl, (hsa 0).tsum_eq_add_tsum_ite 0]
      congr 1
      · simp [a, toDual_zero]
      · exact tsum_congr fun k => by simp [b]
    · simp [b, hχ]
  have h3 : ((Fintype.card G * cosetSum Abar s u om - 1 : ℝ) : ℂ) = ∑ χ, ∑' k, b χ k := by
    rw [Complex.ofReal_sub, h1]
    simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp
  have h4 : ‖∑ χ, ∑' k, b χ k‖ₑ ≤ eps Abar s := by
    rw [eps_eq_chars hA, ENNReal.tsum_prod', tsum_fintype]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
    refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun k => ?_)
    simp only [b]
    split_ifs
    · simp
    · rw [← ofReal_norm, hna]
  rw [← h3, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs] at h4
  exact (ENNReal.ofReal_le_ofReal_iff hε0).1 (h4.trans hε)

lemma cosetSum_mem {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : eps Abar s ≤ ENNReal.ofReal ε) (u : ι → ℝ)
    (om : G) : (1 - ε) / Fintype.card G ≤ cosetSum Abar s u om ∧
      cosetSum Abar s u om ≤ (1 + ε) / Fintype.card G := by
  have h := abs_le.1 (cosetSum_diag hA hs hε0 hε u om)
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  exact ⟨by rw [div_le_iff₀ hc]; linarith [h.1], by rw [le_div_iff₀ hc]; linarith [h.2]⟩

noncomputable def convs (μ : E ι) (S₀ : Matrix ι ι ℝ) (s : ι → ℝ) (x : E ι) : ℝ :=
  ∫ u, phi s (x - u).ofLp ∂N μ S₀

lemma integrable_phi_sub' {s : ι → ℝ} (hs : ∀ i, 0 < s i) (ν : Measure (E ι)) [IsFiniteMeasure ν]
    (x : E ι) : Integrable (fun u : E ι => phi s (x - u).ofLp) ν := by
  refine Integrable.of_bound (C := ∏ i : ι, 1 / (s i * √(2 * π)))
    ((continuous_phi _).comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (phi_pos hs _)]
  exact phi_le hs _

lemma continuous_convs (μ : E ι) (S₀ : Matrix ι ι ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) :
    Continuous (convs μ S₀ s) := by
  unfold convs
  refine continuous_of_dominated (bound := fun _ => ∏ i : ι, 1 / (s i * √(2 * π)))
    (fun x => ((continuous_phi _).comp (by fun_prop)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun u => ?_) (integrable_const _)
    (Filter.Eventually.of_forall fun u => (continuous_phi _).comp (by fun_prop))
  rw [Real.norm_eq_abs, abs_of_pos (phi_pos hs _)]
  exact phi_le hs _

lemma convs_nonneg (μ : E ι) (S₀ : Matrix ι ι ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : E ι) :
    0 ≤ convs μ S₀ s x := integral_nonneg fun _ => (phi_pos hs _).le

lemma ofReal_convs (μ : E ι) (S₀ : Matrix ι ι ℝ) {s : ι → ℝ} (hs : ∀ i, 0 < s i) (x : E ι) :
    ENNReal.ofReal (convs μ S₀ s x) = ∫⁻ u, ENNReal.ofReal (phi s (x - u).ofLp) ∂N μ S₀ :=
  ofReal_integral_eq_lintegral_ofReal (integrable_phi_sub' hs _ x)
    (Filter.Eventually.of_forall fun _ => (phi_pos hs _).le)

lemma N_eq_withDensity_convs (μ : E ι) {S : Matrix ι ι ℝ} {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) :
    N μ S = volume.withDensity fun x =>
      ENNReal.ofReal (convs μ (S - diagonal fun i => s i ^ 2) s x) := by
  have h := N_conv μ hS (posSemidef_diag_sq s)
  rw [sub_add_cancel] at h
  rw [← h, N_diag_eq_withDensity 0 hs]
  have hm : Measurable fun x : E ι => ENNReal.ofReal (phi s (x - 0).ofLp) :=
    ENNReal.measurable_ofReal.comp ((continuous_phi _).measurable.comp (by fun_prop))
  rw [conv_withDensity_volume _ hm]
  congr 1
  funext x
  rw [ofReal_convs μ _ hs]
  simp only [sub_zero]

lemma convs_unique (μ : E ι) {S : Matrix ι ι ℝ} {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) {f : E ι → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hd : N μ S = volume.withDensity fun x => ENNReal.ofReal (f x)) :
    f = convs μ (S - diagonal fun i => s i ^ 2) s := by
  have hc := continuous_convs μ (S - diagonal fun i => s i ^ 2) hs
  rw [N_eq_withDensity_convs μ hs hS] at hd
  have hd := (withDensity_eq_iff_of_sigmaFinite
    (ENNReal.measurable_ofReal.comp hc.measurable).aemeasurable
    (ENNReal.measurable_ofReal.comp hf.measurable).aemeasurable).mp hd
  refine (Continuous.ae_eq_iff_eq volume hf hc).mp ?_
  filter_upwards [hd] with x hx
  exact ((ENNReal.ofReal_eq_ofReal_iff (convs_nonneg μ _ hs x) (hf0 x)).mp hx).symm

theorem S1 {Abar : (ι → ℤ) →+ G} (hA : Function.Surjective Abar) {s : ι → ℝ} (hs : ∀ i, 0 < s i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : eps Abar s ≤ ENNReal.ofReal ε) (μ : E ι) {S : Matrix ι ι ℝ}
    (hS : (S - diagonal fun i => s i ^ 2).PosSemidef) {f : E ι → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hd : N μ S = volume.withDensity fun x => ENNReal.ofReal (f x)) (om : G) :
    ∑' z : {z : ι → ℤ // Abar z = om}, ENNReal.ofReal (f (intE z)) ∈
      Set.Icc (ENNReal.ofReal ((1 - ε) / Fintype.card G))
        (ENNReal.ofReal ((1 + ε) / Fintype.card G)) := by
  set S₀ := S - diagonal fun i => s i ^ 2
  have e : ∑' z : {z : ι → ℤ // Abar z = om}, ENNReal.ofReal (f (intE z)) =
      ∫⁻ u, ENNReal.ofReal (cosetSum Abar s u.ofLp om) ∂N μ S₀ := by
    rw [convs_unique μ hs hS hf hf0 hd]
    simp only [ofReal_convs μ _ hs]
    have hm : ∀ z : {z : ι → ℤ // Abar z = om},
        Measurable fun u : E ι => ENNReal.ofReal (phi s (intE z.1 - u).ofLp) := fun z =>
      ENNReal.measurable_ofReal.comp ((continuous_phi s).measurable.comp (by fun_prop))
    rw [← lintegral_tsum fun z => (hm z).aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [cosetSum, ENNReal.ofReal_tsum_of_nonneg
      (fun z => by split_ifs; exacts [(phi_pos hs _).le, le_rfl]) (summable_coset Abar hs _ om)]
    refine (tsum_subtype {z : ι → ℤ | Abar z = om}
      (fun z => ENNReal.ofReal (phi s (intE z - u).ofLp))).trans (tsum_congr fun z => ?_)
    by_cases hz : Abar z = om
    · rw [Set.indicator_of_mem (by exact hz), if_pos hz]; rfl
    · rw [Set.indicator_of_notMem (by exact hz), if_neg hz, ENNReal.ofReal_zero]
  rw [e]
  have h := fun u : E ι => cosetSum_mem hA hs hε0 hε u.ofLp om
  constructor
  · calc _ = ∫⁻ _, ENNReal.ofReal ((1 - ε) / Fintype.card G) ∂N μ S₀ := by simp
      _ ≤ _ := lintegral_mono fun u => ENNReal.ofReal_le_ofReal (h u).1
  · calc _ ≤ ∫⁻ _, ENNReal.ofReal ((1 + ε) / Fintype.card G) ∂N μ S₀ :=
          lintegral_mono fun u => ENNReal.ofReal_le_ofReal (h u).2
      _ = _ := by simp

end Rime.Lemmas.Hints
