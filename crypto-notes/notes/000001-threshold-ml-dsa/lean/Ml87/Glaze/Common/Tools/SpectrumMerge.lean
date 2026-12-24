import Ml87.Glaze.Common.Tools.SpectrumTilt
/-! # Sums of Gaussian draws, bounded by one draw -/
noncomputable section
namespace Common.Spectrum
open Classical Finset Real Common.Subgaussian
open scoped ENNReal
variable {ι κ β : Type} [Fintype ι] [Fintype κ]

/-- The sum of two centred discrete Gaussians lies under a multiple of one. -/
theorem add_gauss_le {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h2 : c ^ 2 = a ^ 2 + b ^ 2) (he : 0 < e) (h : e * c ≤ a * b) (z : ℤ) :
    mean (gauss b 0) (fun y => gauss a 0 (z - y)) ≤ .ofReal (exp (2 * Gauss.delta e)) * gauss c 0 z := by
  set w := a * b / c with hw
  have hw0 : 0 < w := by positivity
  have ta := Gauss.theta_pos ha 0
  have tb := Gauss.theta_pos hb 0
  have tc := Gauss.theta_pos hc 0
  have e1 : ∀ y : ℤ, gauss b 0 y * gauss a 0 (z - y) = .ofReal (Gauss.rho c (z - 0) / (Gauss.theta a 0 * Gauss.theta b 0) *
      Gauss.rho w (y - b ^ 2 * z / c ^ 2)) := fun y => by
    rw [Gauss.gauss_apply ha.ne', Gauss.gauss_apply hb.ne', ← ENNReal.ofReal_mul (div_pos (Gauss.rho_pos _ _) tb).le, div_mul_div_comm,
      div_mul_eq_mul_div, mul_comm (Gauss.theta b 0), Gauss.rho, Gauss.rho, Gauss.rho, Gauss.rho, ← exp_add, ← exp_add]
    congr 3
    have h3 : a ^ 2 + b ^ 2 ≠ 0 := by positivity
    rw [hw, div_pow, h2]; push_cast; field_simp; ring
  simp only [mean, e1]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (div_pos (Gauss.rho_pos _ _) (mul_pos ta tb)).le (Gauss.rho_pos _ _).le)
    ((Gauss.summable_rho hw0 _).mul_left _), tsum_mul_left, Gauss.gauss_apply hc.ne', ← ENNReal.ofReal_mul (exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have ew : e ≤ w := (le_div_iff₀ hc).2 h
  have ec : e ≤ c := ew.trans ((div_le_iff₀ hc).2 (by nlinarith [sq_nonneg (a - b), mul_pos ha hb]))
  have h1 := (Gauss.theta_mem he ew (b ^ 2 * z / c ^ 2)).2
  have h3 := (Gauss.theta_mem he ec 0).2
  have h4 := mul_le_mul (Gauss.le_theta_zero ha) (Gauss.le_theta_zero hb) (by positivity) ta.le
  have d0 := Gauss.delta_nonneg e
  have d1 : 1 + Gauss.delta e ≤ exp (Gauss.delta e) := (add_comm _ _).trans_le (add_one_le_exp _)
  change _ * Gauss.theta w _ ≤ _
  rw [div_mul_eq_mul_div, mul_div_assoc, mul_comm, div_eq_inv_mul (Gauss.rho _ _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Gauss.rho_pos _ _).le
  rw [← div_eq_mul_inv, div_le_div_iff₀ (mul_pos ta tb) tc, two_mul, exp_add]
  calc _ ≤ w * √(2 * π) * (1 + Gauss.delta e) * (c * √(2 * π) * (1 + Gauss.delta e)) := mul_le_mul h1 h3 tc.le (by positivity)
    _ = (1 + Gauss.delta e) * (1 + Gauss.delta e) * (a * √(2 * π) * (b * √(2 * π))) := by rw [hw]; field_simp
    _ ≤ _ := by gcongr

theorem add_pi_le {a b c e : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hc : ∀ i, 0 < c i) (h2 : ∀ i, c i ^ 2 = a i ^ 2 + b i ^ 2)
    (he : ∀ i, 0 < e i) (h : ∀ i, e i * c i ≤ a i * b i) (g : (ι → ℤ) → ℝ≥0∞) :
    mean (Subgaussian.pi fun i => gauss (b i) 0) (fun y => mean (Subgaussian.pi fun i => gauss (a i) 0) fun x => g (y + x)) ≤
      .ofReal (exp (∑ i, 2 * Gauss.delta (e i))) * mean (Subgaussian.pi fun i => gauss (c i) 0) g := by
  have e1 : ∀ y, mean (Subgaussian.pi fun i => gauss (a i) 0) (fun x => g (y + x)) = ∑' z, (∏ i, gauss (a i) 0 (z i - y i)) * g z := fun y => by
    rw [mean, ← (Equiv.subRight y).tsum_eq]
    simp only [Equiv.subRight_apply, add_sub_cancel, pi_apply, Pi.sub_apply]
  simp only [e1]
  rw [mean, mean, ← ENNReal.tsum_mul_left]
  simp only [← ENNReal.tsum_mul_left, ← mul_assoc]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun z => ?_
  rw [ENNReal.tsum_mul_right]
  refine mul_le_mul' ((mean_pi_prod (fun i => gauss (b i) 0) fun i y => gauss (a i) 0 (z i - y)).trans_le ?_) le_rfl
  rw [ofReal_exp_sum, pi_apply, ← prod_mul_distrib]
  exact prod_le_prod' fun i _ => add_gauss_le (ha i) (hb i) (hc i) (h2 i) (he i) (h i) _

/-- The sum of the draws in `A` may be read as one Gaussian draw. -/
theorem merge {P : κ → PMF β} {c : β → ι → ℤ} {u : ι → ℝ} (u0 : ∀ i, 0 < u i) {A : Finset κ} (hA : A.Nonempty) :
    (∀ k ∈ A, (P k).map c = Subgaussian.pi fun i => gauss (u i) 0) → ∀ G : (κ → β) → (ι → ℤ) → ℝ≥0∞,
    (∀ k ∈ A, ∀ y b, G (Function.update y k b) = G y) → mean (Subgaussian.pi P) (fun y => G y (∑ k ∈ A, c (y k))) ≤
      .ofReal (exp (∑ i, 2 * #A * Gauss.delta (u i / √2))) *
        mean (Subgaussian.pi P) fun y => mean (Subgaussian.pi fun i => gauss (√(#A : ℝ) * u i) 0) (G y) := by
  have d0 := fun i => Gauss.delta_nonneg (u i / √2)
  have one : ∀ k, (P k).map c = (Subgaussian.pi fun i => gauss (u i) 0) → ∀ F : (κ → β) → (ι → ℤ) → ℝ≥0∞,
      (∀ y b, F (Function.update y k b) = F y) → mean (Subgaussian.pi P) (fun y => F y (c (y k))) =
        mean (Subgaussian.pi P) fun y => mean (Subgaussian.pi fun i => gauss (u i) 0) (F y) := fun k hk F hF => by
    conv_lhs => rw [pi_update P k]
    simp only [mean_bind, mean_map, hF, Function.update_self, ← hk]
  induction hA using Finset.Nonempty.cons_induction with
  | singleton k =>
    intro hP G hG
    simp only [sum_singleton, card_singleton, Nat.cast_one, sqrt_one, one_mul]
    rw [one k (hP k (by simp)) G (hG k (by simp))]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (one_le_exp (sum_nonneg fun i _ => by have := d0 i; positivity)))
  | cons k A hk hA ih =>
    intro hP G hG
    have n1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
    simp only [sum_cons, card_cons]
    refine (ih (fun j hj => hP j (by simp [hj])) (fun y n => G y (c (y k) + n)) fun j hj y b => by
      rw [hG j (by simp [hj]), Function.update_of_ne (ne_of_mem_of_not_mem hj hk).symm]).trans ?_
    rw [one k (hP k (by simp)) (fun y x => mean (Subgaussian.pi fun i => gauss (√(#A : ℝ) * u i) 0) fun n => G y (x + n))
      fun y b => by rw [hG k (by simp)]]
    refine (mul_le_mul' le_rfl (mean_mono _ fun y _ => add_pi_le (c := fun i => √(#A + 1 : ℕ) * u i) (e := fun i => u i / √2)
      (fun i => by have := u0 i; positivity) u0 (fun i => by have := u0 i; positivity) (fun i => ?_) (fun i => by have := u0 i; positivity)
      (fun i => ?_) (G y))).trans_eq ?_
    · rw [mul_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]; push_cast; ring
    · have := u0 i
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), show √(#A : ℝ) * u i * u i * √2 = u i * (√((#A : ℝ) * 2) * u i) by
        rw [sqrt_mul (by positivity)]; ring]
      gcongr
      push_cast; linarith
    · rw [mean_mul, ← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← sum_add_distrib]
      congr 4
      funext i; push_cast; ring
end Common.Spectrum
