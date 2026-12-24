import LowerBounds.Reject.Masked.Proof.PartHardy
/-! # The mean square of a part -/
noncomputable section
namespace LowerBounds.Reject.Masked
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

namespace PartNorm
variable {θ θ' : ℝ}

/-- The difference of the two averaged weights is the divergence of `root`. -/
theorem diff_eq (h : PartSum) (K : ℝ) (h0 : 0 < θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) (t' t : ℝ) :
    t * root K θ θ' t' t - θ * root' K θ θ' t' t = cut K (θ + θ') (t' + t) - cut K θ' t' := by
  have hs : √θ ≠ 0 := (sqrt_pos.2 h0).ne'
  have n : ‖(!₂[√θ, 0] : Euc (Fin 2))‖ ^ 2 = θ := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_sqrt h0.le]
  have := (h (Fin 2) K θ θ' h0.le h0' h1).2.2 !₂[√θ, 0] !₂[0, 1] !₂[t / √θ, t'] n
  have a : ⟪(!₂[√θ, 0] : Euc (Fin 2)), (!₂[t / √θ, t'] : Euc (Fin 2))⟫_ℝ = t := by
    simp [PiLp.inner_apply, Fin.sum_univ_two, hs]
  have b : ⟪(!₂[0, 1] : Euc (Fin 2)), (!₂[t / √θ, t'] : Euc (Fin 2))⟫_ℝ = t' := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  rwa [part_eq K h0.le h0' h1, real_inner_self_eq_norm_sq, n, a, b, add_comm t] at this

/-- The forms of three orthogonal vectors. -/
theorem map_triple {α : Type} [Fintype α] {a b c : Euc α} (h1 : ⟪a, b⟫_ℝ = 0) (h2 : ⟪a, c⟫_ℝ = 0) (h3 : ⟪b, c⟫_ℝ = 0) :
    (normal α).map (fun g => (⟪a, g⟫_ℝ, ⟪b, g⟫_ℝ, ⟪c, g⟫_ℝ)) =
      (gauss (‖a‖ ^ 2)).prod ((gauss (‖b‖ ^ 2)).prod (gauss (‖c‖ ^ 2))) := by
  have h := map_inners ![a, b, c] fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp_all [real_inner_comm]
  set μ : Fin 3 → Measure ℝ := fun i => gaussianReal 0 (‖![a, b, c] i‖ ^ 2).toNNReal
  have p := ((MeasurePreserving.id (μ 0)).prod (measurePreserving_piFinTwo fun j => μ ((0 : Fin 3).succAbove j))).comp
    (measurePreserving_piFinSuccAbove μ 0)
  have q := p.map_eq
  rw [← h, Measure.map_map p.measurable (by fun_prop)] at q
  exact q

theorem inner_mean (n a b : ℝ) (hn : 0 ≤ n) :
    ∫⁻ x, ENNReal.ofReal ((a + x * b) ^ 2) ∂gauss n = ENNReal.ofReal (a ^ 2 + n * b ^ 2) := by
  have i1 : Integrable (fun t : ℝ => t) (gauss n) := IsGaussian.integrable_id
  have i2 : Integrable (fun t : ℝ => t ^ 2) (gauss n) := (memLp_id_gaussianReal 2).integrable_sq
  have v : ∫ t, t ^ 2 ∂gauss n = n := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := n.toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable] at this
    simpa [Real.coe_toNNReal n hn] using this
  have e : ∀ x, (a + x * b) ^ 2 = a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2 := fun x => by ring
  rw [← ofReal_integral_eq_lintegral_ofReal _ (ae_of_all _ fun x => sq_nonneg _)]
  · simp_rw [e]
    rw [integral_add ((integrable_const _).fun_add (i1.const_mul _)) (i2.const_mul _),
      integral_add (integrable_const _) (i1.const_mul _), integral_const_mul, integral_const_mul, v, integral_id_gaussianReal]
    simp [mul_comm]
  · simp_rw [e]
    exact ((integrable_const _).fun_add (i1.const_mul _)).fun_add (i2.const_mul _)

theorem abs_sq_le {a C : ℝ} (h : |a| ≤ C) : |a ^ 2| ≤ C ^ 2 := by
  rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The mean square of the difference at a fixed second form. -/
theorem sq_diff (K : ℝ) (h0 : 0 ≤ θ) (h1 : θ + θ' < 1) (t' : ℝ) :
    Integrable (fun t => (cut K (θ + θ') (t' + t) - cut K θ' t') ^ 2) (gauss θ) ∧
      ∫ t, (cut K (θ + θ') (t' + t) - cut K θ' t') ^ 2 ∂gauss θ =
        ∫ t, cut K (θ + θ') (t' + t) ^ 2 ∂gauss θ - cut K θ' t' ^ 2 := by
  have m : Measurable fun t => cut K (θ + θ') (t' + t) := (measurable_cut h1 K).comp (by fun_prop)
  have i1 := integrable_of_le (gauss θ) m fun t => abs_cut_le h1 K _
  have i2 := integrable_of_le (gauss θ) (m.pow_const 2) fun t => abs_sq_le (abs_cut_le h1 K _)
  have e : ∀ t, (cut K (θ + θ') (t' + t) - cut K θ' t') ^ 2 =
      cut K (θ + θ') (t' + t) ^ 2 - 2 * cut K θ' t' * cut K (θ + θ') (t' + t) + cut K θ' t' ^ 2 := fun t => by ring
  simp_rw [e]
  refine ⟨(i2.sub' (i1.const_mul _)).fun_add (integrable_const _), ?_⟩
  rw [integral_add (i2.sub' (i1.const_mul _)) (integrable_const _), integral_sub i2 (i1.const_mul _), integral_const_mul,
    mean_cut h0 h1]
  simp; ring

/-- The mean square of the difference. -/
theorem mean_diff (K : ℝ) (h0 : 0 ≤ θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) :
    Integrable (fun t' => ∫ t, (cut K (θ + θ') (t' + t) - cut K θ' t') ^ 2 ∂gauss θ) (gauss θ') ∧
      ∫ t', ∫ t, (cut K (θ + θ') (t' + t) - cut K θ' t') ^ 2 ∂gauss θ ∂gauss θ' = both K (θ + θ') - both K θ' := by
  have h2 : θ' < 1 := by linarith
  have m := (measurable_cut h1 K).pow_const 2
  have i1 : Integrable (fun t' => ∫ t, cut K (θ + θ') (t' + t) ^ 2 ∂gauss θ) (gauss θ') :=
    (integrable_of_le ((gauss θ').prod (gauss θ)) (m.comp measurable_add)
      fun p => abs_sq_le (abs_cut_le h1 K _)).integral_prod_left
  have i2 := integrable_of_le (gauss θ') ((measurable_cut h2 K).pow_const 2) fun t => abs_sq_le (abs_cut_le h2 K t)
  simp_rw [fun t' => (sq_diff K h0 h1 t').2]
  refine ⟨i1.sub' i2, ?_⟩
  rw [integral_sub i1 i2, conv h0' h0 m fun t => abs_sq_le (abs_cut_le h1 K t), add_comm θ', sq_cut (by linarith) h1,
    sq_cut h0' h2]

/-- The square of a part, as a function of three forms. -/
def square (K θ θ' c : ℝ) (p : ℝ × ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((c * (cut K (θ + θ') (p.1 + p.2.1) - cut K θ' p.1) + p.2.2 * root K θ θ' p.1 p.2.1) ^ 2)

theorem measurable_square (K c : ℝ) (h0 : 0 ≤ θ) (h1 : θ + θ' < 1) : Measurable (square K θ θ' c) := by
  have m1 := measurable_cut h1 K
  have m0 := measurable_cut (show θ' < 1 by linarith) K
  have m2 : Measurable fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) := by fun_prop
  have mr := (measurable_root K (θ := θ) (θ' := θ')).comp m2
  exact ((((m1.comp (measurable_fst.add measurable_snd.fst)).sub (m0.comp measurable_fst)).const_mul c).add
    (measurable_snd.snd.mul mr)).pow_const 2 |>.ennreal_ofReal

theorem square_le (h : PartSum) (K c : ℝ) {n : ℝ} (hn : 0 ≤ n) (h0 : 0 < θ) (h0' : 0 ≤ θ') (h1 : θ + θ' < 1) (t' : ℝ) :
    ∫⁻ q, square K θ θ' c (t', q) ∂(gauss θ).prod (gauss n) ≤
      ENNReal.ofReal ((n + c ^ 2 * θ) / θ * ∫ t, (cut K (θ + θ') (t' + t) - cut K θ' t') ^ 2 ∂gauss θ) := by
  have m2 : Measurable fun t : ℝ => (t', t) := measurable_prodMk_left
  have m3 : Measurable fun q : ℝ × ℝ => (t', q) := measurable_prodMk_left
  have mh := (measurable_root K (θ := θ) (θ' := θ')).comp m2
  have mh' := (measurable_root' K (θ := θ) (θ' := θ')).comp m2
  have mq := (measurable_square K c h0.le h1).comp m3
  simp only [Function.comp_def] at mh mh' mq
  have bh := abs_root_le K h0.le h0' h1 t'
  have ih := integrable_of_le (gauss θ) (mh.pow_const 2) fun t => abs_sq_le (bh t).1
  have id := (sq_diff K h0.le h1 t').1
  have hh := hardy h0 (hasDerivAt_root K h0.le h0' h1 t') mh mh' (fun t => (bh t).1) fun t => (bh t).2
  simp_rw [diff_eq h K h0 h0' h1] at hh
  rw [lintegral_prod _ mq.aemeasurable]
  simp only [square, inner_mean _ _ _ hn, mul_pow]
  rw [← ofReal_integral_eq_lintegral_ofReal ((id.const_mul _).fun_add (ih.const_mul _))
      (ae_of_all _ fun t => by positivity),
    integral_add (id.const_mul _) (ih.const_mul _), integral_const_mul, integral_const_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [add_div, mul_div_cancel_right₀ _ h0.ne', add_mul, add_comm, div_mul_eq_mul_div, mul_div_assoc]
  exact add_le_add_left (mul_le_mul_of_nonneg_left ((le_div_iff₀' h0).2 hh) hn) _

end PartNorm
open PartNorm

theorem partNorm_of (h : PartSum) : PartNorm := by
  intro α _ K θ θ' d d' e h0 h1 hd hd' hdd hed
  have h0' : 0 ≤ θ' := hd' ▸ sq_nonneg _
  obtain ⟨iD, eD⟩ := mean_diff K h0.le h0' h1
  have nn : ∀ t', 0 ≤ ∫ t, (cut K (θ + θ') (t' + t) - cut K θ' t') ^ 2 ∂gauss θ := fun t' =>
    integral_nonneg fun t => sq_nonneg _
  refine ⟨sub_nonneg.1 (by rw [← eD]; exact integral_nonneg nn), ?_⟩
  obtain ⟨c, hc⟩ : ∃ c, c = ⟪e, d⟫_ℝ / ‖d‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = e - c • d := ⟨_, rfl⟩
  have o1 : ⟪ξ, d⟫_ℝ = 0 := by rw [hξ, hc]; exact inner_rest e d
  have o2 : ⟪ξ, d'⟫_ℝ = 0 := by rw [hξ, inner_sub_left, real_inner_smul_left, hed, hdd]; simp
  have he : e = ξ + c • d := by rw [hξ, sub_add_cancel]
  have ed : ⟪e, d⟫_ℝ = c * θ := by rw [hc, hd, div_mul_cancel₀ _ h0.ne']
  have ne : ‖e‖ ^ 2 = ‖ξ‖ ^ 2 + c ^ 2 * θ := by
    rw [he, norm_add_sq_real, real_inner_smul_right, o1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hd]; ring
  have mF := measurable_square K c h0.le h1
  have e1 : ∀ g, ‖part K θ θ' d d' e g‖ₑ ^ 2 = square K θ θ' c (⟪d', g⟫_ℝ, ⟪d, g⟫_ℝ, ⟪ξ, g⟫_ℝ) := fun g => by
    have eg : ⟪e, g⟫_ℝ = ⟪ξ, g⟫_ℝ + c * ⟪d, g⟫_ℝ := by rw [he, inner_add_left, real_inner_smul_left]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs, part_eq K h0.le h0' h1, eg, ed]
    simp only [square, ← diff_eq h K h0 h0' h1]
    congr 2; ring
  simp_rw [e1]
  rw [← lintegral_map mF (by fun_prop), map_triple (by rw [real_inner_comm, hdd]) (by rw [real_inner_comm, o2])
    (by rw [real_inner_comm, o1]), hd, hd', lintegral_prod _ mF.aemeasurable, ← eD, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (iD.const_mul _) (ae_of_all _ fun t' => mul_nonneg (by positivity) (nn t')), ne]
  exact lintegral_mono fun t' => square_le h K c (sq_nonneg _) h0 h0' h1 t'

end LowerBounds.Reject.Masked
