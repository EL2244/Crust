import Common.Smoothing.Proof.Law
/-! # Coset sums of a Gaussian with a real frequency shift -/
noncomputable section
namespace RimeCapped.Shifted
open Classical Finset Real Matrix Common Smoothing
variable {k ι : Type} [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι]

theorem hasSum_fin (n : ℕ) : ∀ g : Fin n → ℤ → ℂ, (∀ i, Summable fun m => ‖g i m‖) →
    HasSum (fun x : Fin n → ℤ => ∏ i, g i (x i)) (∏ i, ∑' m, g i m) := by
  induction n with
  | zero => intro g _; simp
  | succ n ih =>
    intro g hs
    have s2 : Summable fun x : Fin n → ℤ => ‖∏ i : Fin n, g i.succ (x i)‖ := by
      simp only [norm_prod]
      exact summable_pi_prod (g := fun (i : Fin n) m => ‖g i.succ m‖) (fun _ _ => norm_nonneg _) fun i => hs _
    have s3 := summable_mul_of_summable_norm (f := g 0) (g := fun x : Fin n → ℤ => ∏ i : Fin n, g i.succ (x i)) (hs 0) s2
    have h := HasSum.mul (f := g 0) (g := fun x : Fin n → ℤ => ∏ i : Fin n, g i.succ (x i)) (hs 0).of_norm.hasSum
      (ih (fun i => g i.succ) fun i => hs _) s3
    have e : (fun p : ℤ × (Fin n → ℤ) => g 0 p.1 * ∏ i : Fin n, g i.succ (p.2 i)) =
        (fun x : Fin (n + 1) → ℤ => ∏ i, g i (x i)) ∘ (Fin.consEquiv fun _ : Fin (n + 1) => ℤ) := by
      funext p
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [e, Equiv.hasSum_iff] at h
    rw [Fin.prod_univ_succ]
    exact h
omit [DecidableEq ι] in
theorem hasSum_pi {g : ι → ℤ → ℂ} (hs : ∀ i, Summable fun m => ‖g i m‖) :
    HasSum (fun x : ι → ℤ => ∏ i, g i (x i)) (∏ i, ∑' m, g i m) := by
  let e := (Fintype.equivFin ι).symm
  have h := hasSum_fin _ (fun i => g (e i)) fun i => hs _
  rw [e.prod_comp fun i => ∑' m, g i m] at h
  refine (Equiv.arrowCongr e (Equiv.refl ℤ)).hasSum_iff.1 ?_
  convert h using 1
  funext x
  simp only [Function.comp]
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr]

omit [DecidableEq ι] in
/-- The sum of a product weight over a coset, by characters. -/
theorem coset_characters (M : Matrix k ι Fq) {g : ι → ℤ → ℂ} (hs : ∀ i, Summable fun m => ‖g i m‖) (w : k → Fq) :
    (q : ℂ) ^ Fintype.card k * ∑' x : ι → ℤ, (if M *ᵥ red x = w then ∏ i, g i (x i) else 0) =
      ∑ a : k → Fq, ψ (-(a ⬝ᵥ w)) * ∏ i, ∑' n : ℤ, g i n * ψ ((Mᵀ *ᵥ a) i * (n : Fq)) := by
  have h (a : k → Fq) := (hasSum_pi (g := fun i n => g i n * ψ ((Mᵀ *ᵥ a) i * (n : Fq))) fun i => by
    simpa only [norm_mul, cs_norm_psi, mul_one] using hs i).mul_left (ψ (-(a ⬝ᵥ w)))
  rw [← (hasSum_sum fun a (_ : a ∈ univ) => h a).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have e (a : k → Fq) : ψ (-(a ⬝ᵥ w)) * ∏ i, g i (x i) * ψ ((Mᵀ *ᵥ a) i * (x i : Fq)) =
      (∏ i, g i (x i)) * ψ (a ⬝ᵥ (M *ᵥ red x - w)) := by
    rw [prod_mul_distrib, ← cs_psi_sum, dotProduct_sub, sub_eq_add_neg, AddChar.map_add_eq_mul, dotProduct_mulVec,
      mulVec_transpose]
    show _ * (_ * ψ (vecMul a M ⬝ᵥ red x)) = _
    ring
  simp only [e]
  rw [← mul_sum, cs_sum_psi_dot]
  by_cases c : M *ᵥ red x = w
  · simp [c, mul_comm]
  · simp [c, sub_eq_zero]

/-- One coordinate of the dual sum at the frequency τ. -/
def dual (v τ : ℝ) : ℝ := ∑' n : ℤ, exp (-(2 * π ^ 2 * v * ((n : ℝ) - τ) ^ 2))
/-- The dual sum at the frequency shift σ. -/
def dualSum (M : Matrix k ι Fq) (v σ : ι → ℝ) : ℝ := ∑ a : k → Fq, ∏ i, dual (v i) (σ i + ((Mᵀ *ᵥ a) i).val / q)
/-- The density times a wave of frequency σ. -/
def wave (v μ σ : ℝ) (n : ℤ) : ℂ := (N v (n - μ) : ℂ) * Complex.exp (2 * π * Complex.I * (σ * n))
/-- The sum of the modulated density over a coset. -/
def waveSum (M : Matrix k ι Fq) (v μ σ : ι → ℝ) (w : k → Fq) : ℂ :=
  ∑' x : ι → ℤ, if M *ᵥ red x = w then ∏ i, wave (v i) (μ i) (σ i) (x i) else 0

theorem dual_nonneg (v τ : ℝ) : 0 ≤ dual v τ := tsum_nonneg fun _ => (exp_pos _).le
theorem norm_wave (v μ σ : ℝ) (n : ℤ) : ‖wave v μ σ n‖ = N v (n - μ) := by
  have e : 2 * π * Complex.I * (σ * n) = ((2 * π * (σ * n) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [wave, norm_mul, e, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg (cs_N_nonneg _ _)]
theorem wave_psi (v μ σ : ℝ) (t : Fq) (n : ℤ) : wave v μ σ n * ψ (t * (n : Fq)) =
    (N v (n - μ) : ℂ) * Complex.exp (2 * π * Complex.I * (((σ + t.val / q : ℝ) : ℂ) * n)) := by
  rw [wave, one_psi_eq, mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring
theorem norm_tsum_wave {v : ℝ} (hv : 0 < v) (μ σ : ℝ) (t : Fq) :
    ‖∑' n : ℤ, wave v μ σ n * ψ (t * (n : Fq))‖ ≤ dual v (σ + t.val / q) := by
  simp only [wave_psi]
  rw [one_poisson hv]
  refine tsum_of_norm_bounded (summable_th_dual hv _).hasSum fun n => le_of_eq ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, norm_of_nonneg (exp_pos _).le]
theorem tsum_wave_zero {v : ℝ} (hv : 0 < v) (σ : ℝ) (t : Fq) :
    ∑' n : ℤ, wave v 0 σ n * ψ (t * (n : Fq)) = dual v (σ + t.val / q) := by
  simp only [wave_psi]
  rw [one_poisson hv, dual, Complex.ofReal_tsum]
  simp
theorem summable_wave {v : ℝ} (hv : 0 < v) (μ σ : ℝ) : Summable fun n => ‖wave v μ σ n‖ := by
  simp only [norm_wave]; exact summable_N hv μ

variable (M : Matrix k ι Fq) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
include hv
omit [DecidableEq ι] in
/-- The modulated coset sum is bounded by the shifted dual sum. -/
theorem norm_waveSum_le (μ σ : ι → ℝ) (w : k → Fq) : (q : ℝ) ^ Fintype.card k * ‖waveSum M v μ σ w‖ ≤ dualSum M v σ := by
  have h := congrArg norm (coset_characters M (fun i => summable_wave (hv i) (μ i) (σ i)) w)
  rw [norm_mul, norm_pow, Complex.norm_natCast] at h
  refine h.trans_le ((norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_))
  rw [norm_mul, cs_norm_psi, one_mul, norm_prod]
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_tsum_wave (hv i) _ _ _
/-- A shift only lowers the Gaussian sum over the whole dual lattice. -/
theorem dualSum_le (σ : ι → ℝ) : dualSum M v σ ≤ 1 + epsM M fun i => dualVar (v i) := by
  have h := coset_characters M (fun i => summable_wave (hv i) 0 (σ i)) 0
  simp only [tsum_wave_zero (hv _), dotProduct_zero, neg_zero, AddChar.map_zero_eq_one, one_mul] at h
  have e : dualSum M v σ = ‖(dualSum M v σ : ℂ)‖ := by
    rw [Complex.norm_real]
    exact (norm_of_nonneg (sum_nonneg fun _ _ => prod_nonneg fun _ _ => dual_nonneg _ _)).symm
  rw [e, dualSum, Complex.ofReal_sum]
  simp only [Complex.ofReal_prod]
  rw [← h, norm_mul, norm_pow, Complex.norm_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    ((sub_le_iff_le_add.1 (abs_le.1 (coset_bound M hv 0 0)).2).trans_eq (add_comm _ _))
  have s : Summable fun x : ι → ℤ => if M *ᵥ red x = 0 then ∏ i, N (v i) ((x i : ℝ) - (0 : ι → ℝ) i) else 0 :=
    (summable_wt hv 0).of_nonneg_of_le (fun x => by split_ifs; exacts [wt_nonneg v 0 x, le_rfl])
      fun x => by split_ifs; exacts [le_rfl, wt_nonneg v 0 x]
  refine (tsum_of_norm_bounded s.hasSum fun x => ?_).trans_eq (by unfold cosetSum; congr)
  split_ifs
  · simp [norm_prod, norm_wave]
  · simp

omit hv in
theorem prod_add_sub_le {α : Type} (s : Finset α) {z r c e : α → ℝ} (z0 : ∀ i, 0 ≤ z i) (r0 : ∀ i, 0 ≤ r i) (hz : ∀ i, z i ≤ c i)
    (hr : ∀ i, r i ≤ e i) : ∏ i ∈ s, (z i + r i) - ∏ i ∈ s, z i ≤ ∏ i ∈ s, (c i + e i) - ∏ i ∈ s, c i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [prod_insert ha]
    have h1 : ∏ i ∈ s, z i ≤ ∏ i ∈ s, (z i + r i) := prod_le_prod₀ (fun i _ => z0 i) fun i _ => le_add_of_nonneg_right (r0 i)
    have h2 : ∏ i ∈ s, (z i + r i) ≤ ∏ i ∈ s, (c i + e i) :=
      prod_le_prod₀ (fun i _ => add_nonneg (z0 i) (r0 i)) fun i _ => add_le_add (hz i) (hr i)
    have h3 := mul_le_mul (hz a) ih (sub_nonneg.2 h1) ((z0 a).trans (hz a))
    have h4 := mul_le_mul (hr a) h2 (prod_nonneg fun i _ => add_nonneg (z0 i) (r0 i)) ((r0 a).trans (hr a))
    linarith
omit hv in
theorem term_le {v ζ : ℝ} (hv : 0 < v) (h1 : ζ < 1) (x σ : ℝ) : exp (-(2 * π ^ 2 * v * (x - σ) ^ 2)) ≤
    exp (2 * π ^ 2 * v * σ ^ 2 * (ζ / (1 - ζ))) * exp (-(2 * π ^ 2 * (ζ * v) * x ^ 2)) := by
  rw [← exp_add, exp_le_exp]
  have h : 0 < 1 - ζ := sub_pos.2 h1
  have e : (x - σ) ^ 2 + σ ^ 2 * (ζ / (1 - ζ)) - ζ * x ^ 2 = ((1 - ζ) * x - σ) ^ 2 / (1 - ζ) := by field_simp; ring
  have p : 0 ≤ 2 * π ^ 2 * v * (((1 - ζ) * x - σ) ^ 2 / (1 - ζ)) := by positivity
  rw [← e] at p
  linarith
omit [DecidableEq ι] in
/-- For a short shift, the nonzero dual vectors keep the share ζ of their squared length. -/
theorem dualSum_near {ζ : ℝ} (h0 : 0 < ζ) (h1 : ζ < 1) (σ : ι → ℝ) :
    dualSum M v σ ≤ exp (-(2 * π ^ 2 * ∑ i, v i * σ i ^ 2)) +
      exp (2 * π ^ 2 * (∑ i, v i * σ i ^ 2) * (ζ / (1 - ζ))) * epsM M fun i => dualVar (ζ * v i) := by
  set c : ι → ℝ := fun i => exp (2 * π ^ 2 * v i * σ i ^ 2 * (ζ / (1 - ζ))) with hc
  have ec : exp (2 * π ^ 2 * (∑ i, v i * σ i ^ 2) * (ζ / (1 - ζ))) = ∏ i, c i := by
    rw [← exp_sum, mul_sum, sum_mul]; exact congrArg exp (sum_congr rfl fun i _ => by ring)
  have ez : exp (-(2 * π ^ 2 * ∑ i, v i * σ i ^ 2)) = ∏ i, exp (-(2 * π ^ 2 * v i * (((0 : ℤ) : ℝ) - σ i) ^ 2)) := by
    rw [← exp_sum, mul_sum, ← sum_neg_distrib]; exact congrArg exp (sum_congr rfl fun i _ => by push_cast; ring)
  have zv (i) := mul_pos h0 (hv i)
  have one (i) (t : Fq) : dual (v i) (σ i + t.val / q) ≤ c i * th (dualVar (ζ * v i)) t := by
    rw [th_dual (zv i), ← tsum_mul_left]
    refine (summable_th_dual (hv i) _).tsum_le_tsum (fun n => ?_) ((summable_th_dual (zv i) _).mul_left _)
    rw [add_comm (σ i), ← sub_sub]
    exact term_le (hv i) h1 _ _
  have zero := prod_add_sub_le univ (z := fun i => exp (-(2 * π ^ 2 * v i * (((0 : ℤ) : ℝ) - σ i) ^ 2)))
    (r := fun i => ∑' n : ℤ, if n = 0 then 0 else exp (-(2 * π ^ 2 * v i * ((n : ℝ) - σ i) ^ 2))) (c := c)
    (e := fun i => c i * eps (ζ * v i)) (fun _ => (exp_pos _).le)
    (fun i => tsum_nonneg fun n => by split_ifs; exacts [le_rfl, (exp_pos _).le])
    (fun i => by simpa [hc] using term_le (hv i) h1 0 (σ i)) fun i => by
      rw [eps, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n => ?_) ((summable_th_dual (hv i) (σ i)).of_nonneg_of_le (fun n => ?_) fun n => ?_)
        ((summable_eps (zv i)).mul_left _) <;> split_ifs
      exacts [(mul_zero _).ge, term_le (hv i) h1 _ _, le_rfl, (exp_pos _).le, (exp_pos _).le, le_rfl]
  have e1 (i) : dual (v i) (σ i + ((0 : Fq).val : ℝ) / q) = exp (-(2 * π ^ 2 * v i * (((0 : ℤ) : ℝ) - σ i) ^ 2)) +
      ∑' n : ℤ, if n = 0 then 0 else exp (-(2 * π ^ 2 * v i * ((n : ℝ) - σ i) ^ 2)) := by
    rw [ZMod.val_zero, Nat.cast_zero, zero_div, add_zero, dual]
    convert (summable_th_dual (hv i) (σ i)).tsum_eq_add_tsum_ite 0
  have e2 (i) : c i + c i * eps (ζ * v i) = c i * th (dualVar (ζ * v i)) 0 := by
    rw [th_zero (dualVar_pos (zv i)), dualVar_dualVar (zv i)]; ring
  simp only [← e1, e2] at zero
  rw [ec, ez, dualSum, epsM, ← add_sum_erase _ _ (mem_univ (0 : k → Fq)), ← add_sum_erase _ _ (mem_univ (0 : k → Fq)),
    mulVec_zero, mul_sub, mul_add, mul_sum, ← prod_mul_distrib]
  have rest : ∑ a ∈ univ.erase (0 : k → Fq), ∏ i, dual (v i) (σ i + ((Mᵀ *ᵥ a) i).val / q) ≤
      ∑ a ∈ univ.erase (0 : k → Fq), (∏ i, c i) * ∏ i, th (dualVar (ζ * v i)) ((Mᵀ *ᵥ a) i) := sum_le_sum fun a _ => by
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => dual_nonneg _ _) fun i _ => one i _
  simp only [Pi.zero_apply]
  linarith
end RimeCapped.Shifted
