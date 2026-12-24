import Ml87.Glaze.Common.Smoothing.Proof.Lift
-- A copy of `Common.Smoothing.Proof.Coset`, cut to what is used here, with no constant changed.
/-! # The Gaussian mass of a coset, by Fourier analysis -/
namespace Common.Smoothing
open Real Finset Matrix

theorem cs_psi_sum {α : Type*} (s : Finset α) (f : α → Fq) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem cs_norm_psi (t : Fq) : ‖ψ t‖ = 1 := AddChar.norm_apply _ _

theorem cs_sum_psi_mul (z : Fq) : ∑ t : Fq, ψ (t * z) = if z = 0 then (q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ψ) z (ZMod.isPrimitive_stdAddChar q)
  rw [h, ZMod.card]
  split_ifs <;> simp

theorem norm_prod_sub_one_le {α : Type*} (s : Finset α) (x : α → ℂ) (t : α → ℝ)
    (h : ∀ i ∈ s, ‖x i - 1‖ ≤ t i - 1) : ‖∏ i ∈ s, x i - 1‖ ≤ ∏ i ∈ s, t i - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self _ _)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have e : x a * ∏ i ∈ s, x i - 1 =
        (x a - 1) * (∏ i ∈ s, x i - 1) + (x a - 1) + (∏ i ∈ s, x i - 1) := by ring
    rw [e]
    have h3 := norm_nonneg (x a - 1)
    have h4 := norm_nonneg (∏ i ∈ s, x i - 1)
    calc _ ≤ ‖x a - 1‖ * ‖∏ i ∈ s, x i - 1‖ + ‖x a - 1‖ + ‖∏ i ∈ s, x i - 1‖ := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) le_rfl)
          rw [norm_mul]
      _ ≤ (t a - 1) * (∏ i ∈ s, t i - 1) + (t a - 1) + (∏ i ∈ s, t i - 1) := by
          gcongr
          exact h3.trans h1
      _ = _ := by ring

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] [Fintype ι] in
theorem cs_sum_psi_dot (z : κ → Fq) :
    ∑ a : κ → Fq, ψ (a ⬝ᵥ z) = if z = 0 then (q : ℂ) ^ Fintype.card κ else 0 := by
  have : ∑ a : κ → Fq, ψ (a ⬝ᵥ z) = ∏ p, ∑ t : Fq, ψ (t * z p) := by
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, dotProduct, cs_psi_sum]
  rw [this]
  simp only [cs_sum_psi_mul]
  split_ifs with hz
  · simp [hz]
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hz
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)

theorem cs_N_nonneg (v x : ℝ) : 0 ≤ N v x := by unfold N; positivity

/-- The one-dimensional character sum. -/
noncomputable def G (v μ : ℝ) (t : Fq) : ℂ := ∑' n : ℤ, (N v ((n : ℝ) - μ) : ℂ) * ψ (t * (n : Fq))

/-- The mass of one residue class. -/
noncomputable def F (v μ : ℝ) (b : Fq) : ℝ :=
  ∑' k : ℤ, N v (((((q : ℤ) * k + (b.val : ℤ) : ℤ)) : ℝ) - μ)

theorem G_eq {v : ℝ} (hv : 0 < v) (μ : ℝ) (t : Fq) :
    G v μ t = ∑ b : Fq, (F v μ b : ℂ) * ψ (t * b) := by
  have hs : Summable fun n : ℤ => (N v ((n : ℝ) - μ) : ℂ) * ψ (t * (n : Fq)) := by
    refine Summable.of_norm ((summable_N hv μ).congr fun n => ?_)
    rw [norm_mul, cs_norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg (cs_N_nonneg _ _)]
  rw [G, tsum_int_eq_sum_res hs]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [F, Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  congr 3
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add, ZMod.natCast_zmod_val]

theorem coset_fourier (M : Matrix κ ι Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) (w : κ → Fq) :
    (((q : ℝ) ^ Fintype.card κ * cosetSum M v μ w : ℝ) : ℂ) =
      ∑ a : κ → Fq, ψ (-(a ⬝ᵥ w)) * ∏ i, G (v i) (μ i) ((Mᵀ *ᵥ a) i) := by
  classical
  have h1 : cosetSum M v μ w =
      ∑ y : ι → Fq, if M *ᵥ y = w then ∏ i, F (v i) (μ i) (y i) else 0 := by
    have := tsum_lift (g := fun i n => N (v i) ((n : ℝ) - μ i)) (fun i n => cs_N_nonneg _ _)
      (fun i => summable_N (hv i) (μ i)) (fun y => M *ᵥ y = w)
    unfold cosetSum F
    convert this
  have h2 : ∀ a : κ → Fq, ∏ i, G (v i) (μ i) ((Mᵀ *ᵥ a) i) =
      ∑ y : ι → Fq, (∏ i, (F (v i) (μ i) (y i) : ℂ)) * ψ (a ⬝ᵥ (M *ᵥ y)) := by
    intro a
    simp only [G_eq (hv _)]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.prod_mul_distrib, ← cs_psi_sum, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    rfl
  simp only [h2, Finset.mul_sum]
  rw [Finset.sum_comm, h1]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have h3 : ∀ a : κ → Fq, ψ (-(a ⬝ᵥ w)) * ((∏ i, (F (v i) (μ i) (y i) : ℂ)) * ψ (a ⬝ᵥ (M *ᵥ y))) =
      (∏ i, (F (v i) (μ i) (y i) : ℂ)) * ψ (a ⬝ᵥ (M *ᵥ y - w)) := by
    intro a
    rw [dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [h3]
  rw [← Finset.mul_sum, cs_sum_psi_dot]
  by_cases hy : M *ᵥ y = w
  · simp [hy, mul_comm]
  · simp [hy, sub_eq_zero]

/-- For a diagonal covariance and any matrix `M` over `ℤ_q`: `q^|κ|` times the Gaussian mass of any coset, at any
centre, lies within `epsM` of 1. -/
theorem coset_bound (M : Matrix κ ι Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) (w : κ → Fq) :
    |(q : ℝ) ^ Fintype.card κ * cosetSum M v μ w - 1| ≤ epsM M (fun i => dualVar (v i)) := by
  classical
  have h := coset_fourier M hv μ w
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h, Complex.ofReal_one, epsM,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : κ → Fq)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : κ → Fq)), add_sub_right_comm,
    add_sub_right_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simp only [zero_dotProduct, neg_zero, AddChar.map_zero_eq_one, one_mul, Matrix.mulVec_zero,
      Pi.zero_apply]
    refine norm_prod_sub_one_le _ _ _ fun i _ => ?_
    have h0 := char_sum_zero_sub (hv i) (μ i)
    have : G (v i) (μ i) 0 - 1 = ((∑' n : ℤ, N (v i) ((n : ℝ) - μ i) - 1 : ℝ) : ℂ) := by
      simp [G, Complex.ofReal_tsum]
    rw [this, Complex.norm_real, Real.norm_eq_abs]
    exact h0
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul, cs_norm_psi, one_mul, norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => char_sum_norm_le (hv i) (μ i) _

end Common.Smoothing
