import LowerBounds.Reject.Gauss.Proof.Step
/-! # Moments of the density ratio

For a party with state `(u, y)` and response `z = y + c u`, the ratio `φ(z) / φ(y)` compares the key-free density of the
response with its density under the key part `u`. It has mean 1, and its higher moments are Gaussian integrals. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Set Function Matrix
open scoped ENNReal NNReal

variable {T R n : ℕ} {D : Type}

theorem mgf_block (C : Matrix (Fin n) (Fin n) ℝ) {τ s : ℝ} (v : ℝ≥0) (hτ : 0 < τ) (hs : 0 ≤ s)
    (hv : 2 * (s * v) * τ ^ 2 < 1) (h1 : ∑ a, ∑ b, C a b ^ 2 ≤ n * τ)
    (h2 : ∀ v : Fin n → ℝ, seen C v ≤ τ ^ 2 * ∑ a, v a ^ 2) :
    ∫⁻ z, ENNReal.ofReal (exp (s * seen C z)) ∂(Measure.pi fun _ : Fin n => gaussianReal 0 v) ≤
      ENNReal.ofReal ((1 - 2 * (s * v) * τ ^ 2) ^ (-(n / (2 * τ)) : ℝ)) := by
  have hg : gaussianReal 0 v = (gaussianReal 0 1).map (fun x => √v * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; congr 1; ext; simp
  have hm : Measurable fun z : Fin n → ℝ => ENNReal.ofReal (exp (s * seen C z)) := by unfold seen; fun_prop
  have hb : 0 < 1 + 2 * -(s * v) * τ ^ 2 := by linarith
  obtain ⟨h0, h⟩ := laplace_general C hτ hb h2
  rw [hg, ← Measure.pi_map_pi (fun _ => Measurable.aemeasurable (by fun_prop)), lintegral_map hm (by fun_prop)]
  simp_rw [seen_smul, sq_sqrt v.coe_nonneg, ← mul_assoc]
  simp only [neg_mul, neg_neg] at h0 h
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero h0) (ae_of_all _ fun z => (exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal (h.trans ?_)
  rw [show 1 + 2 * -(s * v) * τ ^ 2 = 1 - 2 * s * v * τ ^ 2 by ring]
  refine rpow_le_rpow_of_exponent_ge (by linarith) (sub_le_self _ (by positivity)) (neg_le_neg ?_)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * τ by positivity)]

namespace Model
variable (M : Model T R n D) (j : Fin T) (d : D)

/-- The key-free density of the response over its density under the key part. -/
def ratio (s : State R n) : ℝ := M.pieceDensity j (s.2 + M.mul d s.1) / M.pieceDensity j s.2

/-- The challenge's squared entries sum to at most `n τ`, and it stretches no key part by more than `τ`. -/
def ChallengesShort (τ : ℝ) : Prop :=
  ∀ d, ∑ a, ∑ b, M.chal d a b ^ 2 ≤ n * τ ∧ ∀ v : Fin n → ℝ, ∑ a, (∑ b, M.chal d a b * v b) ^ 2 ≤ τ ^ 2 * ∑ a, v a ^ 2

theorem measurable_ratio : Measurable (M.ratio j d) :=
  ((M.measurable_pieceDensity j).comp (measurable_snd.add ((M.measurable_mul d).comp measurable_fst))).div
    ((M.measurable_pieceDensity j).comp measurable_snd)

theorem ratio_nonneg (s : State R n) : 0 ≤ M.ratio j d s := div_nonneg (M.pieceDensity_nonneg j _) (M.pieceDensity_nonneg j _)

theorem pieceDensity_pos (h : M.PiecesOk) (y : Vec R n) : 0 < M.pieceDensity j y :=
  Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (M.pieceVar_ne j h i.1)

theorem density_mul_ratio (h : M.PiecesOk) (z u : Vec R n) :
    M.pieceDensity j (z - M.mul d u) * M.ratio j d (u, z - M.mul d u) = M.pieceDensity j z := by
  rw [ratio, sub_add_cancel, mul_div_cancel₀ _ (M.pieceDensity_pos j h _).ne']

theorem ratio_mean (h : M.PiecesOk) : ∫⁻ s, ENNReal.ofReal (M.ratio j d s) ∂M.stateDist j = 1 := by
  rw [M.lintegral_stateDist j d h (M.measurable_ratio j d).ennreal_ofReal]
  simp_rw [← ENNReal.ofReal_mul (M.pieceDensity_nonneg j _), M.density_mul_ratio j d h, lintegral_const, measure_univ,
    mul_one]
  simpa using (M.lintegral_pieceDist j h (f := fun _ => 1) measurable_const).symm

theorem ratio_eq (h : M.PiecesOk) (u y : Vec R n) : M.ratio j d (u, y) =
    exp (-(∑ i, M.mul d u i / M.pieceVar j i.1 * y i) - (∑ i, M.mul d u i ^ 2 / M.pieceVar j i.1) / 2) := by
  rw [ratio, div_eq_iff (M.pieceDensity_pos j h _).ne', Finset.sum_div, ← Finset.sum_neg_distrib,
    ← Finset.sum_sub_distrib, exp_sum, pieceDensity, pieceDensity, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hv : (M.pieceVar j i.1 : ℝ) ≠ 0 := by exact_mod_cast M.pieceVar_ne j h i.1
  simp only [gaussianPDFReal, Pi.add_apply, sub_zero]
  rw [mul_left_comm, ← exp_add]; congr 2; field_simp; ring

/-- The bound on the moment of order `s + 1`. -/
def moment (τ : ℝ) (s : ℕ) : ℝ :=
  ∏ r, (1 - (s ^ 2 + s) * (M.spread j r ^ 2 / (M.share j r * M.width r ^ 2)) * τ ^ 2) ^ (-(n / (2 * τ)) : ℝ)

theorem ratio_moment (h : M.PiecesOk) {τ : ℝ} (hτ : 0 < τ) (hc : M.ChallengesShort τ) (s : ℕ)
    (hs : ∀ r, (s ^ 2 + s) * (M.spread j r ^ 2 / (M.share j r * M.width r ^ 2)) * τ ^ 2 < 1) :
    ∫⁻ x, ENNReal.ofReal (M.ratio j d x ^ (s + 1)) ∂M.stateDist j ≤ ENNReal.ofReal (M.moment j τ s) := by
  have hv : ∀ r, (0 : ℝ) < M.pieceVar j r := fun r => by exact_mod_cast pos_iff_ne_zero.2 (M.pieceVar_ne j h r)
  have inner : ∀ u, ∫⁻ y, ENNReal.ofReal (M.ratio j d (u, y) ^ (s + 1)) ∂M.pieceDist j =
      ∏ r, ENNReal.ofReal (exp ((s ^ 2 + s) / (2 * M.pieceVar j r) * seen (M.chal d)ᵀ fun a => u (r, a))) := fun u => by
    set q := ∑ i, M.mul d u i ^ 2 / M.pieceVar j i.1 with hq
    have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => by positivity
    let a : Fin R × Fin n → ℝ := fun i => -(s + 1) * (M.mul d u i / M.pieceVar j i.1)
    have e1 : ∀ y, M.ratio j d (u, y) ^ (s + 1) = exp (-((s + 1) * q / 2)) * exp (1 * ∑ i, a i * y i) := fun y => by
      rw [M.ratio_eq j d h, ← hq, ← exp_nat_mul, ← exp_add]
      simp only [a, mul_assoc, ← Finset.mul_sum]; push_cast; ring_nf
    have e2 : ∑ i, a i ^ 2 * (M.pieceVar j i.1 : ℝ) = (s + 1) ^ 2 * q := by
      rw [hq, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by have := hv i.1; simp only [a]; field_simp
    have hm : Measurable fun t : ℝ => ENNReal.ofReal (exp (1 * t)) := by fun_prop
    simp_rw [e1, ENNReal.ofReal_mul (exp_pos _).le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_map hm (by fun_prop), pieceDist, map_linear,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal 1) (ae_of_all _ fun t => (exp_pos _).le)]
    have e3 := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := (∑ i, a i ^ 2 * (M.pieceVar j i.1 : ℝ)).toNNReal)) 1
    rw [mgf] at e3
    rw [e3, e2, Real.coe_toNNReal _ (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add,
      ← ENNReal.ofReal_prod_of_nonneg fun r _ => (exp_pos _).le, ← exp_sum]
    congr 2
    have e4 : q = ∑ r, (seen (M.chal d)ᵀ fun a => u (r, a)) / M.pieceVar j r := by
      simp only [hq, Fintype.sum_prod_type, seen, mul, transpose_apply, Finset.sum_div]
    rw [show ∑ r, ((s : ℝ) ^ 2 + s) / (2 * M.pieceVar j r) * (seen (M.chal d)ᵀ fun a => u (r, a)) = (s ^ 2 + s) / 2 * q by
      rw [e4, Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring]
    ring
  have hc' := Measure.infinitePi_map_curry
    (fun (r : Fin R) (_ : Fin n) => gaussianReal 0 (M.spread j r ^ 2).toNNReal)
  simp only [Measure.infinitePi_eq_pi] at hc'
  have hf : ∀ r, Measurable fun y : Fin n → ℝ =>
      ENNReal.ofReal (exp ((s ^ 2 + s) / (2 * M.pieceVar j r) * seen (M.chal d)ᵀ y)) := fun r => by
    unfold seen; fun_prop
  rw [stateDist, lintegral_prod _ ((M.measurable_ratio j d).pow_const _).ennreal_ofReal.aemeasurable]
  simp_rw [inner]
  have := lintegral_pi_prod (fun r : Fin R => Measure.pi fun _ : Fin n => gaussianReal 0 (M.spread j r ^ 2).toNNReal) hf
  rw [← hc', lintegral_map_equiv] at this
  refine this.trans_le ?_
  rw [moment, ENNReal.ofReal_prod_of_nonneg fun r _ => rpow_nonneg (sub_pos.2 (hs r)).le _]
  refine Finset.prod_le_prod' fun r _ => ?_
  have e : 2 * ((s ^ 2 + s) / (2 * M.pieceVar j r) * ((M.spread j r ^ 2).toNNReal : ℝ)) * τ ^ 2 =
      (s ^ 2 + s) * (M.spread j r ^ 2 / (M.share j r * M.width r ^ 2)) * τ ^ 2 := by
    rw [Real.coe_toNNReal _ (sq_nonneg _), ← M.coe_pieceVar j h]; have := hv r; field_simp
  rw [← e]
  exact mgf_block (M.chal d)ᵀ _ hτ (by have := hv r; positivity) (e ▸ hs r)
    (by rw [Finset.sum_comm]; exact (hc d).1) (hc d).2

end Model
end LowerBounds.Reject.Gauss
