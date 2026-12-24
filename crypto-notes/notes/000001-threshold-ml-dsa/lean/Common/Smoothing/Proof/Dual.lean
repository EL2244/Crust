import Common.Smoothing.Proof.Coset
/-! # The error term as a sum over the dual lattice -/
namespace Common.Smoothing
open Real Finset Matrix MeasureTheory

section General
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- ξ = Mᵀ a / q + k. -/
noncomputable def dualVec (M : Matrix κ ι Fq) (p : (κ → Fq) × (ι → ℤ)) : ι → ℝ :=
  fun i => (((Mᵀ *ᵥ p.1) i).val : ℝ) / q + p.2 i

omit [DecidableEq ι] in
/-- epsM is the sum of exp(-2π² Σ v_i ξ_i²) over all ξ = Mᵀ a / q + k, minus the term ξ = 0. -/
theorem epsM_eq_dual_sum (M : Matrix κ ι Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    epsM M (fun i => dualVar (v i)) =
      ∑ a : κ → Fq, ∑' k : ι → ℤ, exp (-(2 * π ^ 2 * ∑ i, v i * dualVec M (a, k) i ^ 2)) - 1 := by
  unfold epsM
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := (hasSum_pi_prod
    (g := fun i (k : ℤ) => exp (-((q : ℝ) * k + (((Mᵀ *ᵥ a) i).val : ℝ)) ^ 2 / (2 * dualVar (v i))))
    (fun _ _ => (exp_pos _).le) (fun i => summable_th (dualVar_pos (hv i)) _)).tsum_eq
  unfold th
  rw [← h]
  refine tsum_congr fun k => ?_
  rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : (q : ℝ) ≠ 0 := by norm_num [q]
  have := (hv i).ne'
  have := Real.pi_ne_zero
  unfold dualVar dualVec
  field_simp
  ring

omit [DecidableEq ι] in
theorem epsM_mono (M : Matrix κ ι Fq) {u u' : ι → ℝ} (hu : ∀ i, 0 < u i) (h : ∀ i, u i ≤ u' i) :
    epsM M u ≤ epsM M u' := by
  unfold epsM
  refine sub_le_sub_right (Finset.sum_le_sum fun a _ => ?_) 1
  exact Finset.prod_le_prod₀ (fun i _ => th_nonneg _ _) fun i _ => th_mono (hu i) (h i) _

/-- A mixture over centres. A Gaussian with covariance Σ ≥ diag(v) is the mixture of N_diag(v) over centres drawn
from ν = N(μ, Σ - diag(v)). -/
theorem coset_bound_mix (M : Matrix κ ι Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (w : κ → Fq)
    (ν : Measure (ι → ℝ)) [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable (fun μ => cosetSum M v μ w) ν) :
    |(q : ℝ) ^ Fintype.card κ * ∫ μ, cosetSum M v μ w ∂ν - 1| ≤
      epsM M (fun i => dualVar (v i)) := by
  have hb := fun μ => coset_bound M hv μ w
  have hm' : AEStronglyMeasurable (fun μ => (q : ℝ) ^ Fintype.card κ * cosetSum M v μ w - 1) ν :=
    (hm.const_mul _).sub aestronglyMeasurable_const
  have hi : Integrable (fun μ => (q : ℝ) ^ Fintype.card κ * cosetSum M v μ w - 1) ν :=
    Integrable.of_bound hm' _ (Filter.Eventually.of_forall hb)
  have hi2 : Integrable (fun μ => (q : ℝ) ^ Fintype.card κ * cosetSum M v μ w) ν := by
    have := hi.add (integrable_const (1 : ℝ))
    refine this.congr (Filter.Eventually.of_forall fun μ => ?_)
    simp
  have e : (q : ℝ) ^ Fintype.card κ * ∫ μ, cosetSum M v μ w ∂ν - 1 =
      ∫ μ, ((q : ℝ) ^ Fintype.card κ * cosetSum M v μ w - 1) ∂ν := by
    rw [integral_sub hi2 (integrable_const _), integral_const_mul]
    simp
  rw [e, ← Real.norm_eq_abs]
  have := norm_integral_le_of_norm_le_const (μ := ν)
    (f := fun μ => (q : ℝ) ^ Fintype.card κ * cosetSum M v μ w - 1)
    (C := epsM M (fun i => dualVar (v i))) (Filter.Eventually.of_forall hb)
  simpa using this

theorem law_generic {α : Type*} [Fintype α] (c : α → ℝ) {K ε : ℝ} (hK : 0 < K)
    (hc : (Fintype.card α : ℝ) = K) (hε1 : ε < 1) (hb : ∀ w, |K * c w - 1| ≤ ε) (w : α) :
    (1 - ε) / (1 + ε) ≤ K * (c w / ∑ w', c w') ∧ K * (c w / ∑ w', c w') ≤ (1 + ε) / (1 - ε) := by
  have hb' := fun w => abs_le.1 (hb w)
  have hKT : K * ∑ w', c w' = ∑ w', K * c w' := Finset.mul_sum _ _ _
  have lo : K * (1 - ε) ≤ K * ∑ w', c w' := by
    have := Finset.card_nsmul_le_sum Finset.univ (fun w' => K * c w') (1 - ε)
      fun w' _ => by linarith [(hb' w').1]
    rwa [nsmul_eq_mul, Finset.card_univ, hc, ← hKT] at this
  have hi : K * ∑ w', c w' ≤ K * (1 + ε) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun w' => K * c w') (1 + ε)
      fun w' _ => by linarith [(hb' w').2]
    rwa [nsmul_eq_mul, Finset.card_univ, hc, ← hKT] at this
  have lo' := le_of_mul_le_mul_left lo hK
  have hi' := le_of_mul_le_mul_left hi hK
  have h0 : 0 < 1 - ε := by linarith
  have hT0 : 0 < ∑ w', c w' := h0.trans_le lo'
  rw [← mul_div_assoc]
  have := hb' w
  constructor
  · exact div_le_div₀ (by linarith) (by linarith) hT0 hi'
  · exact div_le_div₀ (by linarith) (by linarith) h0 lo'

theorem card_fun_Fq : (Fintype.card (κ → Fq) : ℝ) = (q : ℝ) ^ Fintype.card κ := by
  rw [Fintype.card_fun, ZMod.card, Nat.cast_pow]

theorem coset_law (M : Matrix κ ι Fq) (v μ : ι → ℝ) {ε : ℝ} (hε1 : ε < 1)
    (hb : ∀ w, |(q : ℝ) ^ Fintype.card κ * cosetSum M v μ w - 1| ≤ ε) (w : κ → Fq) :
    (1 - ε) / (1 + ε) ≤ (q : ℝ) ^ Fintype.card κ * (cosetSum M v μ w / ∑ w', cosetSum M v μ w') ∧
      (q : ℝ) ^ Fintype.card κ * (cosetSum M v μ w / ∑ w', cosetSum M v μ w') ≤ (1 + ε) / (1 - ε) :=
  law_generic (cosetSum M v μ) (pow_pos (by norm_num [q]) _) card_fun_Fq hε1 hb w

omit [DecidableEq ι] in
/-- The coset sums add up to the total Gaussian mass of ℤ^ι. -/
theorem sum_cosetSum (M : Matrix κ ι Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) :
    ∑ w, cosetSum M v μ w = ∑' x : ι → ℤ, ∏ i, N (v i) ((x i : ℝ) - μ i) := by
  have hs := summable_pi_prod (g := fun i n => N (v i) ((n : ℝ) - μ i))
    (fun _ _ => cs_N_nonneg _ _) fun i => summable_N (hv i) (μ i)
  unfold cosetSum
  rw [← Summable.tsum_finsetSum]
  · refine tsum_congr fun x => ?_
    rw [Finset.sum_ite_eq]; simp
  · intro w _
    refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) hs
    · split_ifs
      · exact Finset.prod_nonneg fun _ _ => cs_N_nonneg _ _
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact Finset.prod_nonneg fun _ _ => cs_N_nonneg _ _

open Classical in
theorem markov_generic {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) (h0 : ∀ a, 0 ≤ f a)
    (G : α → Prop) {a b : ℝ} (hb : 0 < b) (hG : ∀ x, f x ≤ b → G x)
    (h : (∑ x, f x) / (Fintype.card α : ℝ) ≤ a * b) :
    (#{x | ¬ G x} : ℝ) / (Fintype.card α : ℝ) ≤ a := by
  have hc : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
  have hm : (#{x | ¬ G x} : ℝ) * b ≤ ∑ x, f x := by
    rw [← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum _ f b fun x hx => ?_).trans ?_
    · by_contra hlt
      exact (Finset.mem_filter.1 hx).2 (hG x (not_le.1 hlt).le)
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => h0 x
  rw [div_le_iff₀ hc] at h ⊢
  have : (#{x | ¬ G x} : ℝ) * b ≤ (a * Fintype.card α) * b := by
    calc _ ≤ _ := hm.trans h
      _ = _ := by ring
  exact le_of_mul_le_mul_right this hb

theorem epsM_blocks {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (M : Matrix κ (ι₁ ⊕ ι₂) Fq) (a b : ℝ) :
    epsM M (fun i => dualVar (Sum.elim (fun _ => a) (fun _ => b) i)) =
      ∑ x : κ → Fq, ∏ i, (Sum.elim (fun _ => th (dualVar a)) (fun _ => th (dualVar b)) i : Fq → ℝ)
        ((Mᵀ *ᵥ x) i) - 1 := by
  unfold epsM
  refine congrArg (· - 1) ?_
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
  rcases i with i | i <;> rfl

end General

end Common.Smoothing
