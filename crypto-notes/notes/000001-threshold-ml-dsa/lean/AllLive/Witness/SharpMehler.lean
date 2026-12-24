import AllLive.Witness.FiguresNorm
import Moulin.Proof.Renyi.HermMehlerAll
/-! # The norm of a damped function from its Hermite coefficients -/
noncomputable section
namespace AllLive.Witness
open Classical Finset MeasureTheory ProbabilityTheory Filter Topology MomentMatching
open scoped ENNReal Nat
open Moulin.Proof.Renyi (mehler herm_mehler herm_mehlerl2 herm_hmem herm_ortho pdf_mul_mehler)

/-- The Hermite coefficient of order `k`. -/
def coefH (g : ℝ → ℝ) (k : ℕ) : ℝ := ∫ y, g y * h k y ∂γ1
theorem memLp_h (k : ℕ) : MemLp (h k) 2 γ1 := by
  have := (herm_hmem k 2).2
  simp only [ENNReal.coe_ofNat] at this; exact this
theorem ortho (j k : ℕ) : ∫ x, h j x * h k x ∂γ1 = if j = k then 1 else 0 := herm_ortho j k
theorem measurable_h (k : ℕ) : Measurable (h k) := (Moulin.Proof.Renyi.mh_continuous_h k).measurable
theorem intMul {f g : ℝ → ℝ} (hf : MemLp f 2 γ1) (hg : MemLp g 2 γ1) : Integrable (fun x => f x * g x) γ1 := hf.integrable_mul hg
theorem cauchy {f g : ℝ → ℝ} (hf : MemLp f 2 γ1) (hg : MemLp g 2 γ1) :
    (∫ x, f x * g x ∂γ1) ^ 2 ≤ (∫ x, f x ^ 2 ∂γ1) * ∫ x, g x ^ 2 ∂γ1 := by
  have a := hf.integrable_sq; have b := hg.integrable_sq; have c : Integrable (fun x => f x * g x) γ1 := hf.integrable_mul hg
  have := discrim_le_zero (a := ∫ x, f x ^ 2 ∂γ1) (b := 2 * ∫ x, f x * g x ∂γ1) (c := ∫ x, g x ^ 2 ∂γ1) fun t => by
    have e (x : ℝ) : (t * f x + g x) ^ 2 = t * t * f x ^ 2 + 2 * t * (f x * g x) + g x ^ 2 := by ring
    have n : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂γ1 := integral_nonneg fun _ => sq_nonneg _
    simp only [e] at n
    rw [integral_add (f := fun x => t * t * f x ^ 2 + 2 * t * (f x * g x)) ((a.const_mul _).add (c.const_mul _)) b, integral_add (a.const_mul _) (c.const_mul _), integral_const_mul,
      integral_const_mul] at n
    linarith
  unfold discrim at this; linarith
variable {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {g : ℝ → ℝ}
include h0 h1
theorem Tr_eq_mehler (hg : Measurable g) (τ : ℝ) : Tr ρ g τ = ∫ y, mehler ρ y τ * g y ∂γ1 := by
  have hv : 0 < 1 - ρ ^ 2 := by nlinarith
  have hne : (NNReal.mk (1 - ρ ^ 2) hv.le) ≠ 0 := fun h => hv.ne' (congrArg NNReal.toReal h)
  have hmap : γ1.map (fun g => ρ * τ + √(1 - ρ ^ 2) * g) = gaussianReal (ρ * τ) (NNReal.mk (1 - ρ ^ 2) hv.le) := by
    have : (fun g : ℝ => ρ * τ + √(1 - ρ ^ 2) * g) = (fun g => ρ * τ + g) ∘ (fun g => √(1 - ρ ^ 2) * g) := rfl
    rw [this, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt hv.le]
  rw [Tr, ← integral_map (f := g) (by fun_prop) hg.aestronglyMeasurable, hmap,
    integral_gaussianReal_eq_integral_smul one_ne_zero, integral_gaussianReal_eq_integral_smul hne]
  congr 1; funext y
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, pdf_mul_mehler h0 h1]
theorem Tr_tendsto (hg : Measurable g) (g2 : MemLp g 2 γ1) (τ : ℝ) :
    Tendsto (fun n => ∑ k ∈ range n, ρ ^ k * coefH g k * h k τ) atTop (𝓝 (Tr ρ g τ)) := by
  obtain ⟨m2, lim⟩ := herm_mehlerl2 ρ τ h0 h1
  have s2 (n : ℕ) : MemLp (fun y => ∑ k ∈ range n, ρ ^ k * h k y * h k τ) 2 γ1 :=
    memLp_finsetSum _ fun k _ => ((memLp_h k).const_mul (ρ ^ k)).mul_const _
  have e (n : ℕ) : Tr ρ g τ - ∑ k ∈ range n, ρ ^ k * coefH g k * h k τ =
      ∫ y, (mehler ρ y τ - ∑ k ∈ range n, ρ ^ k * h k y * h k τ) * g y ∂γ1 := by
    simp only [sub_mul, sum_mul]
    have i (k : ℕ) := intMul (((memLp_h k).const_mul (ρ ^ k)).mul_const (h k τ)) g2
    rw [integral_sub (intMul m2 g2) (integrable_finsetSum _ fun k _ => i k), Tr_eq_mehler h0 h1 hg, integral_finsetSum _ fun k _ => i k]
    congr 1; refine sum_congr rfl fun k _ => ?_
    rw [coefH, ← integral_const_mul, ← integral_mul_const]; congr 1; funext y; ring
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n => ?_) (by simpa using (lim.mul_const (∫ x, g x ^ 2 ∂γ1)).sqrt)
  rw [Real.norm_eq_abs, abs_sub_comm, e]
  exact Real.abs_le_sqrt (cauchy (m2.sub (s2 n)) g2)
omit h0 h1 in
theorem integral_sum_sq (a : ℕ → ℝ) (n : ℕ) : ∫ x, (∑ k ∈ range n, a k * h k x) ^ 2 ∂γ1 = ∑ k ∈ range n, a k ^ 2 := by
  have i (j k : ℕ) : Integrable (fun x => a j * h j x * (a k * h k x)) γ1 :=
    ((memLp_h j).const_mul _).integrable_mul ((memLp_h k).const_mul _)
  simp only [sq, sum_mul_sum]
  rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => i j k]
  refine sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ fun k _ => i j k, sum_eq_single j (fun k _ n => ?_) fun n => absurd hj n] <;>
    simp only [mul_mul_mul_comm (a _) (h _ _), integral_const_mul, ortho]
  · simp
  · simp [n.symm]
/-- A bound on all partial sums of the damped squares bounds the norm. -/
theorem n2_Tr_le_of (hg : Measurable g) (g2 : MemLp g 2 γ1) {c : ℝ} (c0 : 0 ≤ c)
    (hc : ∀ n, ∑ k ∈ range n, (ρ ^ 2) ^ k * coefH g k ^ 2 ≤ c ^ 2) : n2 (Tr ρ g) ≤ .ofReal c := by
  refine n2_le c0 ?_
  have mS (n : ℕ) : Measurable fun x => ∑ k ∈ range n, ρ ^ k * coefH g k * h k x :=
    Finset.measurable_sum _ fun k _ => (measurable_h k).const_mul _
  calc _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal ((∑ k ∈ range n, ρ ^ k * coefH g k * h k x) ^ 2)) atTop ∂γ1 :=
        lintegral_congr fun x => ((ENNReal.tendsto_ofReal ((Tr_tendsto h0 h1 hg g2 x).pow 2)).liminf_eq).symm
    _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((∑ k ∈ range n, ρ ^ k * coefH g k * h k x) ^ 2) ∂γ1) atTop :=
        lintegral_liminf_le fun n => ((mS n).pow_const 2).ennreal_ofReal
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => by
      rw [← ofReal_integral_eq_lintegral_ofReal (MemLp.integrable_sq (memLp_finsetSum _ fun k _ => (memLp_h k).const_mul _))
        (ae_of_all _ fun _ => sq_nonneg _), integral_sum_sq]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) (hc n))
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k])
omit h0 h1 in
theorem bessel (g2 : MemLp g 2 γ1) (n : ℕ) : ∑ k ∈ range n, coefH g k ^ 2 ≤ ∫ x, g x ^ 2 ∂γ1 := by
  have s2 : MemLp (fun x => ∑ k ∈ range n, coefH g k * h k x) 2 γ1 := memLp_finsetSum _ fun k _ => (memLp_h k).const_mul _
  have e : ∫ x, g x * ∑ k ∈ range n, coefH g k * h k x ∂γ1 = ∑ k ∈ range n, coefH g k ^ 2 := by
    simp only [mul_sum]
    rw [integral_finsetSum _ fun k _ => intMul g2 ((memLp_h k).const_mul _)]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_left_comm (g _), integral_const_mul]; rw [sq]; rfl
  have c := cauchy g2 s2
  rw [e, integral_sum_sq] at c
  have n0 : 0 ≤ ∑ k ∈ range n, coefH g k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases n0.eq_or_lt with z | z
  · rw [← z]; exact integral_nonneg fun _ => sq_nonneg _
  · nlinarith
/-- The first `J` coefficients and the whole norm bound the damped norm. -/
theorem n2_Tr_le_head (hg : Measurable g) (g2 : MemLp g 2 γ1) {c q s : ℝ} (J : ℕ) (c0 : 0 ≤ c) (hq : ρ ^ 2 ≤ q)
    (hs : ∫ x, g x ^ 2 ∂γ1 ≤ s) (hc : ∑ k ∈ range J, q ^ k * coefH g k ^ 2 + q ^ J * s ≤ c ^ 2) : n2 (Tr ρ g) ≤ .ofReal c := by
  refine n2_Tr_le_of h0 h1 hg g2 c0 fun n => le_trans ?_ hc
  have r0 : 0 ≤ ρ ^ 2 := sq_nonneg _
  have r1 : ρ ^ 2 ≤ 1 := by nlinarith
  calc _ ≤ ∑ k ∈ range (J + n), (ρ ^ 2) ^ k * coefH g k ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
    _ = ∑ k ∈ range J, (ρ ^ 2) ^ k * coefH g k ^ 2 + ∑ k ∈ Ico J (J + n), (ρ ^ 2) ^ k * coefH g k ^ 2 :=
        (sum_range_add_sum_Ico _ (by omega)).symm
    _ ≤ _ := by
      refine add_le_add (sum_le_sum fun k _ => by gcongr) ?_
      calc _ ≤ ∑ k ∈ Ico J (J + n), q ^ J * coefH g k ^ 2 := sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
              ((pow_le_pow_of_le_one r0 r1 (mem_Ico.1 hk).1).trans (pow_le_pow_left₀ r0 hq J)) (sq_nonneg _)
        _ ≤ q ^ J * ∑ k ∈ range (J + n), coefH g k ^ 2 := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.2 (mem_Ico.1 hk).2)
            fun _ _ _ => sq_nonneg _) (pow_nonneg (r0.trans hq) _)
        _ ≤ _ := mul_le_mul_of_nonneg_left ((bessel g2 _).trans hs) (pow_nonneg (r0.trans hq) _)
/-- For a function that is not negative, the damped norm is at most its mean under the weight `e^(y²/4)`, up to a factor. -/
theorem n2_Tr_le_weight (hg : Measurable g) (g2 : MemLp g 2 γ1) (g0 : ∀ y, 0 ≤ g y) {κ X : ℝ} (κ0 : 0 ≤ κ)
    (hκ : (√(1 - (ρ ^ 2) ^ 2))⁻¹ ≤ κ ^ 2) (hi : Integrable (fun y => g y * Real.exp (y ^ 2 / 4)) γ1)
    (hX : ∫ y, g y * Real.exp (y ^ 2 / 4) ∂γ1 ≤ X) : n2 (Tr ρ g) ≤ .ofReal (κ * X) := by
  have X0 : 0 ≤ X := (integral_nonneg fun y => mul_nonneg (g0 y) (Real.exp_pos _).le).trans hX
  refine n2_Tr_le_of h0 h1 hg g2 (mul_nonneg κ0 X0) fun n => ?_
  set c := ρ ^ 2
  have c0 : 0 ≤ c := sq_nonneg _
  have c1 : c < 1 := by simp only [c]; nlinarith
  set A := ∑ k ∈ range n, c ^ k * coefH g k ^ 2
  have A0 : 0 ≤ A := sum_nonneg fun _ _ => by positivity
  have diag (y : ℝ) : ∑ k ∈ range n, c ^ k * h k y ^ 2 ≤ (κ * Real.exp (y ^ 2 / 4)) ^ 2 := by
    have := sum_le_hasSum (range n) (fun k _ => by rw [mul_assoc]; exact mul_nonneg (pow_nonneg c0 _) (mul_self_nonneg _))
      (herm_mehler c y y c0 c1)
    refine le_trans (le_of_eq (sum_congr rfl fun k _ => by rw [sq, mul_assoc]; rfl)) (this.trans ?_)
    rw [mul_pow, ← Real.exp_nat_mul, mehler]
    refine mul_le_mul hκ (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (sq_nonneg _)
    have d : 0 < 1 - c ^ 2 := by nlinarith
    have : y ^ 2 * (1 - c) ^ 2 / (2 * (1 - c ^ 2)) ≥ 0 := by positivity
    rw [show -(y - c * y) ^ 2 = -(y ^ 2 * (1 - c) ^ 2) by ring, neg_div]; push_cast; linarith
  have e : A = ∫ y, g y * ∑ k ∈ range n, c ^ k * coefH g k * h k y ∂γ1 := by
    simp only [mul_sum]
    rw [integral_finsetSum _ fun k _ => intMul g2 ((memLp_h k).const_mul _)]
    refine sum_congr rfl fun k _ => ?_
    simp only [mul_left_comm (g _), integral_const_mul]; rw [sq, mul_assoc]; rfl
  have pt (y : ℝ) : ∑ k ∈ range n, c ^ k * coefH g k * h k y ≤ √A * (κ * Real.exp (y ^ 2 / 4)) := by
    refine Real.le_sqrt_of_sq_le (x := _) (y := A * (κ * Real.exp (y ^ 2 / 4)) ^ 2) ?_ |>.trans_eq
      (by rw [Real.sqrt_mul A0, Real.sqrt_sq (by positivity)])
    refine (sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (f := fun k => c ^ k * coefH g k ^ 2) (g := fun k => c ^ k * h k y ^ 2)
      (fun _ _ => by positivity) (fun _ _ => by positivity) fun k _ => by ring).trans (mul_le_mul_of_nonneg_left (diag y) A0)
  have le : A ≤ √A * (κ * X) := by
    calc A ≤ ∫ y, √A * κ * (g y * Real.exp (y ^ 2 / 4)) ∂γ1 := e.trans_le <| integral_mono
            (intMul g2 (memLp_finsetSum _ fun k _ => (memLp_h k).const_mul _)) (hi.const_mul _) fun y => by
              have := mul_le_mul_of_nonneg_left (pt y) (g0 y); simp only; nlinarith
      _ ≤ _ := by rw [integral_const_mul, mul_assoc]; gcongr
  nlinarith [Real.sq_sqrt A0, Real.sqrt_nonneg A, mul_nonneg κ0 X0]
end AllLive.Witness
