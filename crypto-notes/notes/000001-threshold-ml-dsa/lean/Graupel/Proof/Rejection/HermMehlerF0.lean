import Graupel.Proof.Rejection.HermAlg
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

variable {Ω : Type} [Fintype Ω]

lemma f0_h_zero (x : ℝ) : h' 0 x = 1 := by simp [h', herm_rec.1]

lemma Law.E_odd (L : Law Ω) {k : ℕ} (hk : Odd k) : L.E (h' k) = 0 := by
  have e : L.E (h' k) = -L.E (h' k) := by
    unfold Law.E
    conv_lhs => rw [← Equiv.sum_comp L.neg]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [L.w_neg, L.val_neg, h', h', herm_parity, hk.neg_one_pow]
    ring
  linarith

theorem herm_lowcoeffs : HermSpec.LowCoeffs := by
  intro Ω _ L ρ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Law.c, Law.E, f0_h_zero, L.sum_w]
  · simp [Law.c, L.E_odd odd_one]
  · have h2 : ∀ x, h' 2 x = (x ^ 2 - 1) / √(2 ! : ℝ) := by
      intro x
      have := herm_rec.2.2 0 x
      simp only [zero_add, herm_rec.1, herm_rec.2.1] at this
      rw [h', this]; congr 1; push_cast; ring
    have : L.E (h' 2) = (∑ ω, L.w ω * L.val ω ^ 2 - ∑ ω, L.w ω) / √(2 ! : ℝ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun ω _ => ?_
      rw [h2]; ring
    rw [Law.c, this, L.var, L.sum_w]; simp
  · intro k hk
    simp [Law.c, L.E_odd hk]

lemma Law.sq_sum_le (L : Law Ω) (a : Ω → ℝ) :
    (∑ ω, L.w ω * a ω) ^ 2 ≤ ∑ ω, L.w ω * a ω ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∑ ω, L.w ω * a ω := ⟨_, rfl⟩
  have h0 : 0 ≤ ∑ ω, L.w ω * (a ω - m) ^ 2 :=
    Finset.sum_nonneg fun ω _ => mul_nonneg (L.w_nonneg ω) (sq_nonneg _)
  have h1 : ∑ ω, L.w ω * (a ω - m) ^ 2
      = ∑ ω, L.w ω * a ω ^ 2 - 2 * m * ∑ ω, L.w ω * a ω + m ^ 2 * ∑ ω, L.w ω := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ω _ => by ring
  rw [h1, L.sum_w, ← hm] at h0
  rw [← hm]
  nlinarith

lemma mehler_diag {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) (τ : ℝ) :
    mehler' z τ τ = (√(1 - z ^ 2))⁻¹ * Real.exp (z * τ ^ 2 / (1 + z)) := by
  unfold mehler'
  congr 2
  have a : (1 - z) ≠ 0 := by linarith
  have b : (1 + z) ≠ 0 := by linarith
  have : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
  rw [this]; field_simp; ring

lemma f0_int_mul {f g : ℝ → ℝ} (hf : MemLp f 2 gaussian₁) (hg : MemLp g 2 gaussian₁) :
    Integrable (fun y => f y * g y) gaussian₁ := hf.integrable_mul hg

lemma continuous_mehler (ρ τ : ℝ) : Continuous fun y => mehler' ρ y τ := by
  unfold mehler'; fun_prop

lemma Law.c_mul (L : Law Ω) (ρ y : ℝ) (k : ℕ) :
    L.c ρ k * h' k y = ∑ ω, L.w ω * (ρ ^ k * h' k y * h' k (L.val ω)) := by
  rw [Law.c, Law.E, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω _ => by ring

lemma Law.d_eq (L : Law Ω) (ρ : ℝ) (k : ℕ) :
    L.d ρ k = L.c ρ k - if k = 0 then 1 else 0 := by
  unfold Law.d
  split_ifs with hk
  · rw [hk, (herm_lowcoeffs Ω L ρ).1]; ring
  · ring

lemma Law.d_mul (L : Law Ω) (ρ y : ℝ) (k : ℕ) :
    L.d ρ k * h' k y = L.c ρ k * h' k y - if k = 0 then 1 else 0 := by
  rw [L.d_eq]
  split_ifs with hk
  · rw [hk, f0_h_zero]; ring
  · ring

theorem f0_of (h1 : HermSpec.Mehler') (h2 : HermSpec.MehlerInt) (h3 : HermSpec.MehlerL2)
    (h4 : HermSpec.MehlerBdd) (h5 : HermSpec.Ortho) (h6 : HermSpec.HMem) : HermSpec.F0 := by
  intro Ω _ L ρ h0 hρ
  have hh : ∀ k, MemLp (h' k) 2 gaussian₁ := fun k => by simpa using (h6 k 2).2
  have hm : ∀ τ, MemLp (fun y => mehler' ρ y τ) 2 gaussian₁ := fun τ => (h3 ρ τ h0 hρ).1
  have hf : L.f0 ρ = fun y => ∑ ω, L.w ω * mehler' ρ y (L.val ω) := rfl
  have cont : Continuous (L.f0 ρ) := by
    rw [hf]
    exact continuous_finsetSum _ fun ω _ => continuous_const.mul (continuous_mehler ρ _)
  have mem : ∀ p : ℝ≥0∞, MemLp (L.f0 ρ) p gaussian₁ := by
    intro p
    refine MemLp.of_bound cont.aestronglyMeasurable
      (∑ ω, L.w ω * ((√(1 - ρ ^ 2))⁻¹ * Real.exp (L.val ω ^ 2 / 2))) (ae_of_all _ fun y => ?_)
    rw [hf, Real.norm_eq_abs, abs_of_nonneg]
    · exact Finset.sum_le_sum fun ω _ =>
        mul_le_mul_of_nonneg_left (h4 ρ y _ h0 hρ).2 (L.w_nonneg ω)
    · exact Finset.sum_nonneg fun ω _ => mul_nonneg (L.w_nonneg ω) (h4 ρ y _ h0 hρ).1.le
  have A : ∀ y, HasSum (fun k => L.d ρ k * h' k y) (L.f0 ρ y - 1) := by
    intro y
    simp only [L.d_mul]
    refine HasSum.sub ?_ (hasSum_ite_eq 0 1)
    simp only [L.c_mul]
    exact hasSum_sum fun ω _ => (h1 ρ y _ h0 hρ).mul_left _
  have B : ∀ k, ∫ y, L.f0 ρ y * h' k y ∂gaussian₁ = L.c ρ k := by
    intro k
    have : ∀ y, L.f0 ρ y * h' k y = ∑ ω, L.w ω * (mehler' ρ y (L.val ω) * h' k y) := by
      intro y
      rw [hf, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ω _ => by ring
    simp only [this]
    rw [integral_finsetSum _ fun ω _ => (f0_int_mul (hm _) (hh k)).const_mul _]
    rw [Law.c, Law.E, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [integral_const_mul, h2 ρ _ k h0 hρ]; ring
  have T : Tendsto (fun n => ∫ y, (L.f0 ρ y - 1 - ∑ k ∈ range n, L.d ρ k * h' k y) ^ 2 ∂gaussian₁)
      atTop (𝓝 0) := by
    set r : ℕ → Ω → ℝ → ℝ := fun n ω y =>
      mehler' ρ y (L.val ω) - ∑ k ∈ range n, ρ ^ k * h' k y * h' k (L.val ω) with hr
    have rm : ∀ n ω, MemLp (r n ω) 2 gaussian₁ := by
      intro n ω
      refine (hm _).sub (memLp_finsetSum _ fun k _ => ?_)
      exact ((hh k).const_mul (ρ ^ k)).mul_const _
    have lim : Tendsto (fun n => ∑ ω, L.w ω * ∫ y, r n ω y ^ 2 ∂gaussian₁) atTop (𝓝 0) := by
      have := tendsto_finsetSum (univ : Finset Ω) fun ω _ =>
        ((h3 ρ (L.val ω) h0 hρ).2.const_mul (L.w ω))
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun y => sq_nonneg _) ?_ lim
    filter_upwards [eventually_gt_atTop 0] with n hn
    have e : ∀ y, L.f0 ρ y - 1 - ∑ k ∈ range n, L.d ρ k * h' k y = ∑ ω, L.w ω * r n ω y := by
      intro y
      simp only [L.d_mul, Finset.sum_sub_distrib, L.c_mul, hr, mul_sub, hf]
      rw [Finset.sum_ite_eq' (range n) 0 fun _ => (1 : ℝ), if_pos (mem_range.2 hn), Finset.sum_comm]
      simp only [Finset.mul_sum]
      ring
    simp only [e]
    have i2 : Integrable (fun y => ∑ ω, L.w ω * r n ω y ^ 2) gaussian₁ :=
      integrable_finsetSum _ fun ω _ => (rm n ω).integrable_sq.const_mul _
    calc ∫ y, (∑ ω, L.w ω * r n ω y) ^ 2 ∂gaussian₁ ≤ ∫ y, ∑ ω, L.w ω * r n ω y ^ 2 ∂gaussian₁ :=
          integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _) i2
            (ae_of_all _ fun y => L.sq_sum_le _)
      _ = _ := by
          rw [integral_finsetSum _ fun ω _ => (rm n ω).integrable_sq.const_mul _]
          exact Finset.sum_congr rfl fun ω _ => integral_const_mul _ _
  refine ⟨A, B, mem, cont, T, ?_⟩
  have gm : MemLp (fun y => L.f0 ρ y - 1) 2 gaussian₁ := (mem 2).sub (memLp_const 1)
  have gh : ∀ k, ∫ y, (L.f0 ρ y - 1) * h' k y ∂gaussian₁ = L.d ρ k := by
    intro k
    have : ∀ y, (L.f0 ρ y - 1) * h' k y = L.f0 ρ y * h' k y - h' 0 y * h' k y := by
      intro y; rw [f0_h_zero]; ring
    simp only [this]
    rw [integral_sub (f0_int_mul (mem 2) (hh k)) (f0_int_mul (hh 0) (hh k)), B, h5, L.d_eq]
    simp only [eq_comm]
  set R : ℕ → ℝ → ℝ := fun n y => L.f0 ρ y - 1 - ∑ k ∈ range n, L.d ρ k * h' k y with hR
  have Rm : ∀ n, MemLp (R n) 2 gaussian₁ := fun n =>
    gm.sub (memLp_finsetSum _ fun k _ => (hh k).const_mul _)
  have Rh : ∀ n, ∫ y, R n y * h' n y ∂gaussian₁ = L.d ρ n := by
    intro n
    have : ∀ y, R n y * h' n y
        = (L.f0 ρ y - 1) * h' n y - ∑ k ∈ range n, L.d ρ k * (h' k y * h' n y) := by
      intro y
      simp only [hR, sub_mul, Finset.sum_mul, mul_assoc]
    simp only [this]
    have ik : ∀ k, Integrable (fun y => L.d ρ k * (h' k y * h' n y)) gaussian₁ :=
      fun k => ((hh k).integrable_mul (hh n)).const_mul _
    rw [integral_sub (f0_int_mul gm (hh n)) (integrable_finsetSum _ fun k _ => ik k), gh,
      integral_finsetSum _ fun k _ => ik k]
    have : ∑ k ∈ range n, ∫ y, L.d ρ k * (h' k y * h' n y) ∂gaussian₁ = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [integral_const_mul, h5, if_neg (mem_range.1 hk).ne, mul_zero]
    rw [this, sub_zero]
  have I : ∀ n, ∫ y, R n y ^ 2 ∂gaussian₁
      = ∫ y, (L.f0 ρ y - 1) ^ 2 ∂gaussian₁ - ∑ k ∈ range n, L.d ρ k ^ 2 := by
    intro n
    induction n with
    | zero => simp [hR]
    | succ n ih =>
      have : ∀ y, R (n + 1) y ^ 2 = R n y ^ 2 - 2 * L.d ρ n * (R n y * h' n y)
          + L.d ρ n ^ 2 * (h' n y * h' n y) := by
        intro y
        simp only [hR, Finset.sum_range_succ]; ring
      simp only [this]
      have i1 : Integrable (fun y => R n y ^ 2) gaussian₁ := (Rm n).integrable_sq
      have i2 : Integrable (fun y => 2 * L.d ρ n * (R n y * h' n y)) gaussian₁ :=
        ((Rm n).integrable_mul (hh n)).const_mul _
      have i3 : Integrable (fun y => L.d ρ n ^ 2 * (h' n y * h' n y)) gaussian₁ :=
        ((hh n).integrable_mul (hh n)).const_mul _
      have i4 : Integrable (fun y => R n y ^ 2 - 2 * L.d ρ n * (R n y * h' n y)) gaussian₁ := i1.sub i2
      rw [integral_add i4 i3, integral_sub i1 i2, integral_const_mul, integral_const_mul,
        Rh, h5, if_pos rfl, ih, Finset.sum_range_succ]
      ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => sq_nonneg _]
  have := (tendsto_const_nhds (x := ∫ y, (L.f0 ρ y - 1) ^ 2 ∂gaussian₁)).sub T
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  have := I n
  simp only [hR] at this
  rw [this]; ring

end Mldsa.LawG
