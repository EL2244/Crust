import Whiteout.Proof.Smoothing.Lift
import Whiteout.Proof.Smoothing.OneDim
/-! # The Gaussian mass of a coset -/

section
namespace Whiteout.Smoothing
open Real Finset Matrix

theorem cs_psi_sum {α : Type*} (s : Finset α) (f : α → Base.Negacyclic.Fq) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]
theorem cs_norm_psi (t : Base.Negacyclic.Fq) : ‖ψ t‖ = 1 := AddChar.norm_apply _ _

theorem cs_sum_psi_mul (z : Base.Negacyclic.Fq) : ∑ t : Base.Negacyclic.Fq, ψ (t * z) = if z = 0 then (Base.Negacyclic.Q : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := ψ) z (ZMod.isPrimitive_stdAddChar Base.Negacyclic.Q)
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
theorem cs_sum_psi_dot (z : κ → Base.Negacyclic.Fq) :
    ∑ a : κ → Base.Negacyclic.Fq, ψ (a ⬝ᵥ z) = if z = 0 then (Base.Negacyclic.Q : ℂ) ^ Fintype.card κ else 0 := by
  have : ∑ a : κ → Base.Negacyclic.Fq, ψ (a ⬝ᵥ z) = ∏ p, ∑ t : Base.Negacyclic.Fq, ψ (t * z p) := by
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ, dotProduct, cs_psi_sum]
  rw [this]
  simp only [cs_sum_psi_mul]
  split_ifs with hz
  · simp [hz]
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hz
    exact Finset.prod_eq_zero (Finset.mem_univ p) (if_neg hp)
theorem cs_N_nonneg (v x : ℝ) : 0 ≤ N v x := by unfold N; positivity
noncomputable def G (v μ : ℝ) (t : Base.Negacyclic.Fq) : ℂ := ∑' n : ℤ, (N v ((n : ℝ) - μ) : ℂ) * ψ (t * (n : Base.Negacyclic.Fq))

noncomputable def F (v μ : ℝ) (b : Base.Negacyclic.Fq) : ℝ :=
  ∑' k : ℤ, N v (((((Base.Negacyclic.Q : ℤ) * k + (b.val : ℤ) : ℤ)) : ℝ) - μ)

theorem G_eq {v : ℝ} (hv : 0 < v) (μ : ℝ) (t : Base.Negacyclic.Fq) :
    G v μ t = ∑ b : Base.Negacyclic.Fq, (F v μ b : ℂ) * ψ (t * b) := by
  have hs : Summable fun n : ℤ => (N v ((n : ℝ) - μ) : ℂ) * ψ (t * (n : Base.Negacyclic.Fq)) := by
    refine Summable.of_norm ((summable_N hv μ).congr fun n => ?_)
    rw [norm_mul, cs_norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg (cs_N_nonneg _ _)]
  rw [G, tsum_int_eq_sum_res hs]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [F, Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun k => ?_
  congr 3
  rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
    zero_mul, zero_add, ZMod.natCast_zmod_val]

theorem coset_fourier (M : Matrix κ ι Base.Negacyclic.Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) (w : κ → Base.Negacyclic.Fq) :
    (((Base.Negacyclic.Q : ℝ) ^ Fintype.card κ * cosetSum M v μ w : ℝ) : ℂ) =
      ∑ a : κ → Base.Negacyclic.Fq, ψ (-(a ⬝ᵥ w)) * ∏ i, G (v i) (μ i) ((Mᵀ *ᵥ a) i) := by
  classical
  have h1 : cosetSum M v μ w =
      ∑ y : ι → Base.Negacyclic.Fq, if M *ᵥ y = w then ∏ i, F (v i) (μ i) (y i) else 0 := by
    have := tsum_lift (g := fun i n => N (v i) ((n : ℝ) - μ i)) (fun i n => cs_N_nonneg _ _)
      (fun i => summable_N (hv i) (μ i)) (fun y => M *ᵥ y = w)
    unfold cosetSum F
    convert this
  have h2 : ∀ a : κ → Base.Negacyclic.Fq, ∏ i, G (v i) (μ i) ((Mᵀ *ᵥ a) i) =
      ∑ y : ι → Base.Negacyclic.Fq, (∏ i, (F (v i) (μ i) (y i) : ℂ)) * ψ (a ⬝ᵥ (M *ᵥ y)) := by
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
  have h3 : ∀ a : κ → Base.Negacyclic.Fq, ψ (-(a ⬝ᵥ w)) * ((∏ i, (F (v i) (μ i) (y i) : ℂ)) * ψ (a ⬝ᵥ (M *ᵥ y))) =
      (∏ i, (F (v i) (μ i) (y i) : ℂ)) * ψ (a ⬝ᵥ (M *ᵥ y - w)) := by
    intro a
    rw [dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
    ring
  simp only [h3]
  rw [← Finset.mul_sum, cs_sum_psi_dot]
  by_cases hy : M *ᵥ y = w
  · simp [hy, mul_comm]
  · simp [hy, sub_eq_zero]

theorem coset_bound (M : Matrix κ ι Base.Negacyclic.Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) (μ : ι → ℝ) (w : κ → Base.Negacyclic.Fq) :
    |(Base.Negacyclic.Q : ℝ) ^ Fintype.card κ * cosetSum M v μ w - 1| ≤ epsM M (fun i => dualVar (v i)) := by
  classical
  have h := coset_fourier M hv μ w
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, h, Complex.ofReal_one, epsM,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : κ → Base.Negacyclic.Fq)),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : κ → Base.Negacyclic.Fq)), add_sub_right_comm,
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

end Whiteout.Smoothing
end

section
namespace Whiteout.Smoothing
open Real Finset Matrix MeasureTheory
section
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

noncomputable def dualVec (M : Matrix κ ι Base.Negacyclic.Fq) (p : (κ → Base.Negacyclic.Fq) × (ι → ℤ)) : ι → ℝ :=
  fun i => (((Mᵀ *ᵥ p.1) i).val : ℝ) / Base.Negacyclic.Q + p.2 i

omit [DecidableEq ι] in
theorem epsM_eq_dual_sum (M : Matrix κ ι Base.Negacyclic.Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    epsM M (fun i => dualVar (v i)) =
      ∑ a : κ → Base.Negacyclic.Fq, ∑' k : ι → ℤ, exp (-(2 * π ^ 2 * ∑ i, v i * dualVec M (a, k) i ^ 2)) - 1 := by
  unfold epsM
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  have h := (hasSum_pi_prod
    (g := fun i (k : ℤ) => exp (-((Base.Negacyclic.Q : ℝ) * k + (((Mᵀ *ᵥ a) i).val : ℝ)) ^ 2 / (2 * dualVar (v i))))
    (fun _ _ => (exp_pos _).le) (fun i => summable_th (dualVar_pos (hv i)) _)).tsum_eq
  unfold th
  rw [← h]
  refine tsum_congr fun k => ?_
  rw [← Real.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hQ : (Base.Negacyclic.Q : ℝ) ≠ 0 := by norm_num [Base.Negacyclic.Q]
  have := (hv i).ne'
  have := Real.pi_ne_zero
  unfold dualVar dualVec
  field_simp
  ring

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

theorem epsM_blocks {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (M : Matrix κ (ι₁ ⊕ ι₂) Base.Negacyclic.Fq) (a b : ℝ) :
    epsM M (fun i => dualVar (Sum.elim (fun _ => a) (fun _ => b) i)) =
      ∑ x : κ → Base.Negacyclic.Fq, ∏ i, (Sum.elim (fun _ => th (dualVar a)) (fun _ => th (dualVar b)) i : Base.Negacyclic.Fq → ℝ)
        ((Mᵀ *ᵥ x) i) - 1 := by
  unfold epsM
  refine congrArg (· - 1) ?_
  refine Finset.sum_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
  rcases i with i | i <;> rfl

end
end Whiteout.Smoothing
end
