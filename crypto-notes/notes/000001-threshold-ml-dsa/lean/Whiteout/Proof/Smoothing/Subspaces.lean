import Whiteout.Proof.Smoothing.OneDim
/-! # Gaussian sums over subspaces -/

namespace Whiteout.Smoothing
open Real Finset Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
noncomputable def coef (u : ℝ) (b : Base.Negacyclic.Fq) : ℝ := th (dualVar u) b / √(2 * π * dualVar u)

theorem coef_nonneg (u : ℝ) (b : Base.Negacyclic.Fq) : 0 ≤ coef u b :=
  div_nonneg (th_nonneg _ _) (Real.sqrt_nonneg _)

theorem coef_scale {u T : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (b : Base.Negacyclic.Fq) :
    coef (T * u) b ≤ √T * coef u b := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  have hTu : 0 < T * u := mul_pos hT0 hu
  have hd : 0 < dualVar u := dualVar_pos hu
  have hd' : 0 < dualVar (T * u) := dualVar_pos hTu
  have hle : dualVar (T * u) ≤ dualVar u := dualVar_anti hu (by nlinarith)
  have heq : 2 * π * dualVar u = T * (2 * π * dualVar (T * u)) := by
    unfold dualVar
    have := Real.pi_pos
    field_simp
  have hs : √(2 * π * dualVar u) = √T * √(2 * π * dualVar (T * u)) := by
    rw [heq, Real.sqrt_mul hT0.le]
  have hp : 0 < √(2 * π * dualVar (T * u)) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  unfold coef
  rw [hs]
  have h1 : √T * (th (dualVar u) b / (√T * √(2 * π * dualVar (T * u)))) =
      th (dualVar u) b / √(2 * π * dualVar (T * u)) := by
    field_simp
  rw [h1]
  exact div_le_div_of_nonneg_right (th_mono hd' hle b) hp.le

omit [Fintype ι] [DecidableEq ι] in
theorem sub_psi_sum (s : Finset ι) (g : ι → Base.Negacyclic.Fq) : ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem sub_norm_psi (t : Base.Negacyclic.Fq) : ‖ψ t‖ = 1 := by
  rw [ψ, ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

open Classical in
noncomputable def orthW (W : Submodule Base.Negacyclic.Fq (ι → Base.Negacyclic.Fq)) (b : ι → Base.Negacyclic.Fq) : ℝ :=
  if ∀ x ∈ W, ∑ i, x i * b i = 0 then (#(univ.filter (fun x : ι → Base.Negacyclic.Fq => x ∈ W)) : ℝ) else 0

theorem orthW_nonneg (W : Submodule Base.Negacyclic.Fq (ι → Base.Negacyclic.Fq)) (b : ι → Base.Negacyclic.Fq) : 0 ≤ orthW W b := by
  unfold orthW
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

open Classical in
theorem char_sum_sub (W : Submodule Base.Negacyclic.Fq (ι → Base.Negacyclic.Fq)) (b : ι → Base.Negacyclic.Fq) :
    ∑ x ∈ univ.filter (fun x : ι → Base.Negacyclic.Fq => x ∈ W), ψ (∑ i, x i * b i) = (orthW W b : ℂ) := by
  unfold orthW
  split_ifs with h
  · rw [Finset.sum_congr rfl (g := fun _ => (1 : ℂ))]
    · simp
    · intro x hx
      rw [h x (Finset.mem_filter.1 hx).2, AddChar.map_zero_eq_one]
  · push Not at h
    obtain ⟨x0, hx0, hne⟩ := h
    set S := ∑ x ∈ univ.filter (fun x : ι → Base.Negacyclic.Fq => x ∈ W), ψ (∑ i, x i * b i) with hS
    have hshift : S = ∑ x ∈ univ.filter (fun x : ι → Base.Negacyclic.Fq => x ∈ W), ψ (∑ i, (x + x0) i * b i) := by
      rw [hS]
      symm
      refine Finset.sum_bij (fun x _ => x + x0) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact W.add_mem hx hx0
      · intro x _ y _ hxy
        exact add_right_cancel hxy
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨y - x0, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact W.sub_mem hy hx0
      · intro x _
        rfl
    have hmul : S = S * ψ (∑ i, x0 i * b i) := by
      conv_lhs => rw [hshift]
      rw [hS, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [add_mul]
    have hne1 : ψ (∑ i, x0 i * b i) ≠ 1 := by
      intro h1
      apply hne
      apply ZMod.injective_stdAddChar (N := Base.Negacyclic.Q)
      rw [AddChar.map_zero_eq_one]
      exact h1
    have : S * (1 - ψ (∑ i, x0 i * b i)) = 0 := by rw [mul_sub, mul_one, ← hmul, sub_self]
    rcases mul_eq_zero.1 this with h0 | h0
    · simpa using h0
    · exact absurd (sub_eq_zero.1 h0).symm hne1

theorem sub_prod_th_fourier {u : ℝ} (hu : 0 < u) (y : ι → Base.Negacyclic.Fq) :
    ((∏ i, th u (y i) : ℝ) : ℂ) =
      ∑ b : ι → Base.Negacyclic.Fq, ((∏ i, coef u (b i) : ℝ) : ℂ) * ψ (∑ i, y i * b i) := by
  rw [Complex.ofReal_prod]
  simp_rw [th_fourier hu]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib, sub_psi_sum, Complex.ofReal_prod]
  rfl

theorem subSum_fourier {u : ℝ} (hu : 0 < u) (W : Submodule Base.Negacyclic.Fq (ι → Base.Negacyclic.Fq)) (c : ι → Base.Negacyclic.Fq) :
    (subSum (th u) W c : ℂ) =
      ∑ b : ι → Base.Negacyclic.Fq, (((∏ i, coef u (b i)) * orthW W b : ℝ) : ℂ) * ψ (∑ i, c i * b i) := by
  classical
  unfold subSum
  rw [Complex.ofReal_sum]
  simp_rw [sub_prod_th_fourier hu]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.ofReal_mul, ← char_sum_sub, ← Finset.mul_sum, mul_assoc, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr (by convert rfl) fun x _ => ?_
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_mul]

theorem subSum_zero {u : ℝ} (hu : 0 < u) (W : Submodule Base.Negacyclic.Fq (ι → Base.Negacyclic.Fq)) :
    subSum (th u) W 0 = ∑ b : ι → Base.Negacyclic.Fq, (∏ i, coef u (b i)) * orthW W b := by
  have h := subSum_fourier hu W 0
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, AddChar.map_zero_eq_one,
    mul_one] at h
  rw [← Complex.ofReal_sum] at h
  exact Complex.ofReal_injective h

theorem subSum_shift_le {u : ℝ} (hu : 0 < u) (W : Submodule Base.Negacyclic.Fq (ι → Base.Negacyclic.Fq)) (c : ι → Base.Negacyclic.Fq) :
    subSum (th u) W c ≤ subSum (th u) W 0 := by
  rw [subSum_zero hu]
  calc subSum (th u) W c ≤ ‖(subSum (th u) W c : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _
    _ ≤ ∑ b : ι → Base.Negacyclic.Fq, ‖(((∏ i, coef u (b i)) * orthW W b : ℝ) : ℂ) * ψ (∑ i, c i * b i)‖ := by
        rw [subSum_fourier hu]; exact norm_sum_le _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [norm_mul, sub_norm_psi, mul_one, Complex.norm_real, Real.norm_of_nonneg]
        exact mul_nonneg (Finset.prod_nonneg fun i _ => coef_nonneg _ _) (orthW_nonneg _ _)

theorem subSum_scale {u T : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (W : Submodule Base.Negacyclic.Fq (ι → Base.Negacyclic.Fq)) :
    subSum (th (T * u)) W 0 ≤ √T ^ Fintype.card ι * subSum (th u) W 0 := by
  have hTu : 0 < T * u := mul_pos (lt_of_lt_of_le one_pos hT) hu
  rw [subSum_zero hu, subSum_zero hTu, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (orthW_nonneg _ _)
  calc ∏ i, coef (T * u) (b i) ≤ ∏ i, (√T * coef u (b i)) :=
        Finset.prod_le_prod₀ (fun i _ => coef_nonneg _ _) (fun i _ => coef_scale hu hT _)
    _ = √T ^ Fintype.card ι * ∏ i, coef u (b i) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

end Whiteout.Smoothing
