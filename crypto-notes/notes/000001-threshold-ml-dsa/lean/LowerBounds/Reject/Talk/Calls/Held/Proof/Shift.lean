import LowerBounds.Reject.Gauss.Proof.Vector
/-! # Independent Gaussians given their sum

Shift independent Gaussians, each in proportion to its variance, so that they add up to an independent draw of their
sum. The shifted values have the distribution of the first draw. The proof compares characteristic functions. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Held
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

variable {E ι : Type} [Fintype E] [Fintype ι]

theorem integral_exp_linear (c v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∫ y, Complex.exp (((∑ i, c i * y i : ℝ) : ℂ) * Complex.I) ∂(Measure.pi fun i => gaussianReal 0 (v i).toNNReal) =
      Complex.exp (((-(∑ i, c i ^ 2 * v i) / 2 : ℝ) : ℂ)) := by
  have e : ∀ y : ι → ℝ, Complex.exp (((∑ i, c i * y i : ℝ) : ℂ) * Complex.I) =
      ∏ i, Complex.exp ((c i : ℂ) * (y i : ℂ) * Complex.I) := fun y => by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [sum_mul]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => Complex.exp ((c i : ℂ) * (x : ℂ) * Complex.I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal _ (hv _)]
  rw [← Complex.exp_sum]
  congr 1; push_cast
  simp only [mul_zero, zero_mul, zero_sub, sum_neg_distrib, neg_div, sum_div, neg_inj]
  exact sum_congr rfl fun i _ => by ring

theorem integral_exp_linear₂ (c v : E → ι → ℝ) (hv : ∀ e i, 0 ≤ v e i) :
    ∫ x, Complex.exp (((∑ e, ∑ i, c e i * x e i : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi fun e => Measure.pi fun i => gaussianReal 0 (v e i).toNNReal) =
      Complex.exp (((-(∑ e, ∑ i, c e i ^ 2 * v e i) / 2 : ℝ) : ℂ)) := by
  have e : ∀ x : E → ι → ℝ, Complex.exp (((∑ e, ∑ i, c e i * x e i : ℝ) : ℂ) * Complex.I) =
      ∏ e, Complex.exp (((∑ i, c e i * x e i : ℝ) : ℂ) * Complex.I) := fun x => by
    rw [← Complex.exp_sum, ← sum_mul, Complex.ofReal_sum]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (fun e (y : ι → ℝ) => Complex.exp (((∑ i, c e i * y i : ℝ) : ℂ) * Complex.I))]
  simp_rw [fun e => integral_exp_linear (c e) (v e) (hv e)]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum]
  congr 2
  simp only [neg_div, sum_neg_distrib, sum_div]

/-- The shift of the values in `A` that makes them add up to `s`. -/
def shift (A : Finset E) [DecidablePred (· ∈ A)] (v : E → ι → ℝ) (s : ι → ℝ) (x : E → ι → ℝ) (e : E) (i : ι) : ℝ :=
  if e ∈ A then x e i + v e i / (∑ a ∈ A, v a i) * (s i - ∑ a ∈ A, x a i) else x e i

theorem preserving_shift (A : Finset E) [DecidablePred (· ∈ A)] (v : E → ι → ℝ) (hv : ∀ e i, 0 ≤ v e i) :
    MeasurePreserving (fun p : (ι → ℝ) × (E → ι → ℝ) => shift A v p.1 p.2)
      ((Measure.pi fun i => gaussianReal 0 (∑ a ∈ A, v a i).toNNReal).prod
        (Measure.pi fun e => Measure.pi fun i => gaussianReal 0 (v e i).toNNReal))
      (Measure.pi fun e => Measure.pi fun i => gaussianReal 0 (v e i).toNNReal) := by
  classical
  have hm : Measurable fun p : (ι → ℝ) × (E → ι → ℝ) => shift A v p.1 p.2 :=
    Measurable.of_eval fun e => Measurable.of_eval fun i => by unfold shift; split_ifs <;> fun_prop
  refine ⟨hm, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  let a : E → ι → ℝ := fun e i => L (Pi.single e (Pi.single i 1))
  have hL : ∀ x : E → ι → ℝ, L x = ∑ e, ∑ i, a e i * x e i := fun x => by
    have : x = ∑ e, ∑ i, x e i • (Pi.single e (Pi.single i 1) : E → ι → ℝ) := by
      funext e i
      simp [Finset.sum_apply, Pi.single_apply, ite_apply]
    conv_lhs => rw [this]
    simp only [map_sum, map_smul, smul_eq_mul, a, mul_comm]
  let b : ι → ℝ := fun i => (∑ e ∈ A, a e i * v e i) / ∑ e ∈ A, v e i
  have hb : ∀ i, b i * ∑ e ∈ A, v e i = ∑ e ∈ A, a e i * v e i := fun i => by
    rcases eq_or_ne (∑ e ∈ A, v e i) 0 with h0 | h0
    · rw [h0, mul_zero, eq_comm]
      exact sum_eq_zero fun e he => by rw [(sum_eq_zero_iff_of_nonneg fun e _ => hv e i).1 h0 e he, mul_zero]
    · exact div_mul_cancel₀ _ h0
  have split : ∀ f : E → ℝ, ∑ e, (if e ∈ A then f e else 0) = ∑ e ∈ A, f e := fun f => by
    rw [← sum_filter]; congr 1; ext e; simp
  have h1 : ∀ p : (ι → ℝ) × (E → ι → ℝ), L (shift A v p.1 p.2) =
      ∑ i, b i * p.1 i + ∑ e, ∑ i, (a e i - if e ∈ A then b i else 0) * p.2 e i := fun p => by
    rw [hL, sum_comm, sum_comm (f := fun e i => (a e i - if e ∈ A then b i else 0) * p.2 e i), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e1 : ∀ e, a e i * shift A v p.1 p.2 e i = a e i * p.2 e i + if e ∈ A then
        a e i * v e i * ((∑ a ∈ A, v a i)⁻¹ * (p.1 i - ∑ a ∈ A, p.2 a i)) else 0 := fun e => by
      unfold shift; split_ifs <;> ring
    have e2 : ∀ e, (a e i - if e ∈ A then b i else 0) * p.2 e i =
        a e i * p.2 e i - if e ∈ A then b i * p.2 e i else 0 := fun e => by split_ifs <;> ring
    simp only [e1, e2, sum_add_distrib, sum_sub_distrib, split, ← sum_mul, ← mul_sum, b]
    ring
  have h2 : ∑ i, b i ^ 2 * ∑ e ∈ A, v e i + ∑ e, ∑ i, (a e i - if e ∈ A then b i else 0) ^ 2 * v e i =
      ∑ e, ∑ i, a e i ^ 2 * v e i := by
    rw [sum_comm, sum_comm (f := fun e i => a e i ^ 2 * v e i), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have e2 : ∀ e, (a e i - if e ∈ A then b i else 0) ^ 2 * v e i = a e i ^ 2 * v e i +
        if e ∈ A then b i ^ 2 * v e i - 2 * b i * (a e i * v e i) else 0 := fun e => by split_ifs <;> ring
    simp only [e2, sum_add_distrib, split, sum_sub_distrib, ← mul_sum, ← hb i]
    ring
  rw [charFunDual_apply, charFunDual_apply, integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [h1, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [integral_prod_mul (fun s : ι → ℝ => Complex.exp (((∑ i, b i * s i : ℝ) : ℂ) * Complex.I))
      fun x : E → ι → ℝ => Complex.exp (((∑ e, ∑ i, (a e i - if e ∈ A then b i else 0) * x e i : ℝ) : ℂ) * Complex.I),
    integral_exp_linear b _ fun i => sum_nonneg fun e _ => hv e i, integral_exp_linear₂ _ v hv]
  simp_rw [hL]
  rw [integral_exp_linear₂ a v hv, ← Complex.exp_add, ← Complex.ofReal_add, ← h2]
  congr 2; ring

/-- The shifted values add up to `s`, apart from places of variance 0, where all values vanish almost surely. -/
theorem sum_shift (A : Finset E) [DecidablePred (· ∈ A)] (v : E → ι → ℝ) (hv : ∀ e i, 0 ≤ v e i) :
    ∀ᵐ p ∂((Measure.pi fun i => gaussianReal 0 (∑ a ∈ A, v a i).toNNReal).prod
        (Measure.pi fun e => Measure.pi fun i => gaussianReal 0 (v e i).toNNReal)),
      ∑ e ∈ A, shift A v p.1 p.2 e = p.1 := by
  have z : ∀ w : ℝ, ∀ᵐ y ∂gaussianReal 0 w.toNNReal, w = 0 → y = 0 := fun w => by
    by_cases h : w = 0
    · simp [h]
    · exact ae_of_all _ fun y h' => absurd h' h
  have h1 : ∀ᵐ p ∂((Measure.pi fun i => gaussianReal 0 (∑ a ∈ A, v a i).toNNReal).prod
      (Measure.pi fun e => Measure.pi fun i => gaussianReal 0 (v e i).toNNReal)),
      ∀ i, ∑ a ∈ A, v a i = 0 → p.1 i = 0 :=
    measurePreserving_fst.quasiMeasurePreserving.ae (p := fun s : ι → ℝ => ∀ i, ∑ a ∈ A, v a i = 0 → s i = 0)
      (ae_all_iff.2 fun i => (measurePreserving_eval (fun i => gaussianReal 0 (∑ a ∈ A, v a i).toNNReal) i).quasiMeasurePreserving.ae (z _))
  have h2 : ∀ᵐ p ∂((Measure.pi fun i => gaussianReal 0 (∑ a ∈ A, v a i).toNNReal).prod
      (Measure.pi fun e => Measure.pi fun i => gaussianReal 0 (v e i).toNNReal)),
      ∀ e i, v e i = 0 → p.2 e i = 0 :=
    measurePreserving_snd.quasiMeasurePreserving.ae (p := fun x : E → ι → ℝ => ∀ e i, v e i = 0 → x e i = 0)
      (ae_all_iff.2 fun e => (measurePreserving_eval (fun e => Measure.pi fun i => gaussianReal 0 (v e i).toNNReal) e).quasiMeasurePreserving.ae
        (p := fun y : ι → ℝ => ∀ i, v e i = 0 → y i = 0) (ae_all_iff.2 fun i =>
          (measurePreserving_eval (fun i => gaussianReal 0 (v e i).toNNReal) i).quasiMeasurePreserving.ae (z _)))
  filter_upwards [h1, h2] with p k1 k2
  funext i
  have e : ∑ e ∈ A, shift A v p.1 p.2 e i =
      ∑ e ∈ A, (p.2 e i + v e i / (∑ a ∈ A, v a i) * (p.1 i - ∑ a ∈ A, p.2 a i)) := sum_congr rfl fun e he => if_pos he
  rw [Finset.sum_apply, e, sum_add_distrib, ← sum_mul, ← sum_div]
  rcases eq_or_ne (∑ e ∈ A, v e i) 0 with h0 | h0
  · rw [k1 i h0, sum_eq_zero fun e he => k2 e i ((sum_eq_zero_iff_of_nonneg fun e _ => hv e i).1 h0 e he)]; simp
  · rw [div_self h0]; ring

/-- Exchange the two middle factors of a product of four. -/
theorem preserving_middle {α β γ δ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ) (ρ : Measure δ) [SFinite μ] [SFinite ν] [SFinite ξ] [SFinite ρ] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ((μ.prod ν).prod (ξ.prod ρ))
      ((μ.prod ξ).prod (ν.prod ρ)) :=
  ((measurePreserving_prodAssoc μ ξ (ν.prod ρ)).symm _).comp <|
    ((MeasurePreserving.id μ).prod ((measurePreserving_prodAssoc ξ ν ρ).comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).comp
        ((measurePreserving_prodAssoc ν ξ ρ).symm _)))).comp (measurePreserving_prodAssoc μ ν (ξ.prod ρ))

end LowerBounds.Reject.Talk.Held
