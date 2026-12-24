import LowerBounds.Reject.Rests.Proof.ShareLate
import LowerBounds.Reject.Rests.Proof.Turn
/-! # Second moments of the forms that measure how the rests share the key -/
noncomputable section
namespace LowerBounds.Reject.Rests.Share
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Masked LowerBounds.Reject.Masked.ErrorLate
open scoped ENNReal NNReal InnerProductSpace

variable {T : ℕ} {α σ : Type} [Fintype α] [Fintype σ]

theorem enorm_sq (a : ℝ) : ‖a‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

/-- The vector `q` in each row of `A`. -/
def copies (A : Finset (Fin T)) (q : Euc σ) : Euc (Fin T × σ) := WithLp.toLp 2 fun p => if p.1 ∈ A then q p.2 else 0

theorem inner_total (A : Finset (Fin T)) (y : Euc (Fin T × σ)) (q : Euc σ) : ⟪total A y, q⟫_ℝ = ⟪copies A q, y⟫_ℝ := by
  simp only [PiLp.inner_apply, total, copies, Fintype.sum_prod_type_right, RCLike.inner_apply, conj_trivial, mul_ite, mul_zero, zero_mul,
    sum_ite_mem, univ_inter, mul_sum, mul_comm]

theorem norm_copies (A : Finset (Fin T)) (q : Euc σ) : ‖copies A q‖ ^ 2 = #A * ‖q‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, copies, Fintype.sum_prod_type_right, ite_pow, mul_sum]
  simp

theorem line (v : Euc α) : Integrable (fun y => ⟪v, y⟫_ℝ) (normal α) ∧ ∫ y, ⟪v, y⟫_ℝ ∂normal α = 0 := by
  have hm : Measurable fun g : Euc α => ⟪v, g⟫_ℝ := by fun_prop
  have i : Integrable (fun x : ℝ => x) ((normal α).map fun g => ⟪v, g⟫_ℝ) := by
    rw [map_inner]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  refine ⟨(integrable_map_measure aestronglyMeasurable_id hm.aemeasurable).1 i, ?_⟩
  rw [← integral_map (f := fun x : ℝ => x) hm.aemeasurable aestronglyMeasurable_id, map_inner, integral_id_gaussianReal]

theorem line_sq (v : Euc α) (c : ℝ) : ∫⁻ y, ‖⟪v, y⟫_ℝ + c‖ₑ ^ 2 ∂normal α = ENNReal.ofReal (‖v‖ ^ 2 + c ^ 2) := by
  have hm : Measurable fun g : Euc α => ⟪v, g⟫_ℝ := by fun_prop
  have h2 : MemLp (fun x : ℝ => x + c) 2 (gaussianReal 0 (‖v‖ ^ 2).toNNReal) := (memLp_id_gaussianReal 2).add (memLp_const c)
  have e := variance_eq_sub h2
  rw [variance_add_const (X := fun x : ℝ => x) aestronglyMeasurable_id, variance_fun_id_gaussianReal,
    integral_add (f := fun x : ℝ => x) ((memLp_id_gaussianReal 1).integrable le_rfl) (integrable_const _), Real.coe_toNNReal _ (sq_nonneg _)] at e
  simp only [enorm_sq]
  rw [← lintegral_map (f := fun x : ℝ => ENNReal.ofReal ((x + c) ^ 2)) (by fun_prop) hm, map_inner, lintegral_sq h2]
  simp only [Pi.pow_apply, id, integral_id_gaussianReal, integral_const, probReal_univ, one_smul, zero_add] at e
  congr 1; linarith

theorem quartic (L : Euc α →L[ℝ] Euc σ) (hl : ∀ x, ‖L x‖ ^ 2 ≤ frob L / 2 * ‖x‖ ^ 2) :
    MemLp (fun y => ‖L y‖ ^ 2) 2 (normal α) ∧ ∫ y, (‖L y‖ ^ 2) ^ 2 ∂normal α ≤ 2 * frob L ^ 2 := by
  obtain ⟨h1, -, h3⟩ := fourth_holds α σ L 0 _ (div_nonneg (Laplace.frob_nonneg L) zero_le_two) hl
  simp only [zero_add, norm_zero] at h1 h3
  exact ⟨h1, by linarith⟩

theorem second {X : Type} [MeasurableSpace X] {ν : Measure X} {G G' : X → Euc α} (hG : MeasurePreserving G ν (normal α))
    (hG' : MeasurePreserving G' ν (normal α)) (A : Finset (Fin T)) (L L' : Euc α →L[ℝ] Euc σ)
    (hl : ∀ x, ‖L x‖ ^ 2 ≤ frob L / 2 * ‖x‖ ^ 2) (hl' : ∀ x, ‖L' x‖ ^ 2 ≤ frob L' / 2 * ‖x‖ ^ 2) :
    ∫⁻ ω, ∫⁻ y, ‖⟪total A y + L (G ω), L' (G' ω)⟫_ℝ‖ₑ ^ 2 ∂normal _ ∂ν ≤
      ENNReal.ofReal (T * frob L' + 2 * (frob L * frob L')) := by
  have f0 := Laplace.frob_nonneg L
  have f0' := Laplace.frob_nonneg L'
  have m : ∀ L : Euc α →L[ℝ] Euc σ, Measurable fun y => ENNReal.ofReal (‖L y‖ ^ 2) := fun L => by fun_prop
  have q : ∀ {G : X → Euc α} (_ : MeasurePreserving G ν (normal α)) (L : Euc α →L[ℝ] Euc σ),
      (∀ x, ‖L x‖ ^ 2 ≤ frob L / 2 * ‖x‖ ^ 2) →
      (∫⁻ ω, ENNReal.ofReal (‖L (G ω)‖ ^ 2) ^ 2 ∂ν) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (√2 * frob L) := fun hG L hl => by
    refine half_le (by have := Laplace.frob_nonneg L; positivity) ?_
    rw [hG.lintegral_comp ((m L).pow_const 2)]
    simp only [← ENNReal.ofReal_pow (sq_nonneg _)]
    rw [lintegral_sq (quartic L hl).1, mul_pow, sq_sqrt zero_le_two]
    exact ENNReal.ofReal_le_ofReal (quartic L hl).2
  have hA : (#A : ℝ) ≤ T := by exact_mod_cast (card_le_univ A).trans_eq (Fintype.card_fin T)
  have pt : ∀ ω, ∫⁻ y, ‖⟪total A y + L (G ω), L' (G' ω)⟫_ℝ‖ₑ ^ 2 ∂normal _ ≤ ENNReal.ofReal T * ENNReal.ofReal (‖L' (G' ω)‖ ^ 2) +
      ENNReal.ofReal (‖L (G ω)‖ ^ 2) * ENNReal.ofReal (‖L' (G' ω)‖ ^ 2) := fun ω => by
    simp only [inner_add_left, inner_total, line_sq, norm_copies]
    rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (add_le_add (by gcongr) ?_)
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  refine (lintegral_mono pt).trans ?_
  rw [lintegral_add_left (f := fun a => ENNReal.ofReal T * ENNReal.ofReal (‖L' (G' a)‖ ^ 2))
    (((m L').comp hG'.measurable).const_mul _), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hG'.lintegral_comp (m L'), ← ofReal_integral_eq_lintegral_ofReal (Laplace.mean_sq L').1 (ae_of_all _ fun _ => sq_nonneg _),
    (Laplace.mean_sq L').2, ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine add_le_add_right ((schwarz ν ((m L).comp hG.measurable).aemeasurable ((m L').comp hG'.measurable).aemeasurable).trans
    ((mul_le_mul' (q hG L hl) (q hG' L' hl')).trans_eq ?_)) _
  rw [← ENNReal.ofReal_mul (by positivity), mul_mul_mul_comm, mul_self_sqrt zero_le_two]

theorem centred (L : Euc α →L[ℝ] Euc σ) (hl : ∀ x, ‖L x‖ ^ 2 ≤ frob L / 2 * ‖x‖ ^ 2) {N b : ℝ} (hN : 0 < N)
    (hb : frob L = b * N) : (Integrable (fun y => ‖L y‖ ^ 2 / N - b) (normal α) ∧ ∫ y, ‖L y‖ ^ 2 / N - b ∂normal α = 0) ∧
      ∫⁻ y, ‖‖L y‖ ^ 2 / N - b‖ₑ ^ 2 ∂normal α ≤ ENNReal.ofReal (b ^ 2) := by
  obtain ⟨h1, h2⟩ := quartic L hl
  have h3 : MemLp (fun y => ‖L y‖ ^ 2 / N) 2 (normal α) := by simpa only [div_eq_inv_mul] using h1.const_mul N⁻¹
  have e : ∫ y, ‖L y‖ ^ 2 / N ∂normal α = b := by rw [integral_div, (Laplace.mean_sq L).2, hb]; field_simp
  refine ⟨⟨(h3.integrable one_le_two).sub (integrable_const _), ?_⟩, ?_⟩
  · rw [integral_sub (h3.integrable one_le_two) (integrable_const _), e]; simp
  have h4 := (Early.quad (normal α) h3 (2 * b) (b ^ 2)).2
  have h5 : MemLp (fun y => ‖L y‖ ^ 2 / N - b) 2 (normal α) := h3.sub (memLp_const b)
  simp only [enorm_sq]
  rw [lintegral_sq h5]
  refine ENNReal.ofReal_le_ofReal ((integral_congr_ae (ae_of_all _ fun y => by ring)).trans_le (h4.trans_le ?_))
  simp only [div_pow, integral_div, (Laplace.mean_sq L).2, probReal_univ, hb]
  rw [hb] at h2
  have : (∫ y, (‖L y‖ ^ 2) ^ 2 ∂normal α) / N ^ 2 ≤ 2 * b ^ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  rw [mul_div_cancel_right₀ _ hN.ne']
  linarith

end LowerBounds.Reject.Rests.Share
