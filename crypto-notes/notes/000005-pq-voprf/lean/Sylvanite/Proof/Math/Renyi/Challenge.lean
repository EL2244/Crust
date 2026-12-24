import Sylvanite.Proof.Math.Renyi.Loss

/-!
The Renyi step when the matrix is decoded from a challenge `x` and the event may depend on `x`
itself, as it does after Fiat-Shamir.
-/

namespace Sylvanite.Math.Renyi

open ENNReal Projection Privacy PMF Matrix

variable {Ω ι κ Key X : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {e : Ω → ℤ}

theorem Ex_exp_le (he : IsBin1 e) {σ F2 : ℝ} {a : ℕ} (ha : 1 ≤ a)
    (hl : Real.pi * a * (a - 1) / σ ^ 2 * F2 < 1) (s : ι → ℤ) (hs : sqNorm s ≤ F2) :
    (Ex (binMat e κ ι) fun R =>
      ENNReal.ofReal (Real.exp (Real.pi * a * (a - 1) / σ ^ 2 * sqNorm (R *ᵥ s)))) ≤
      maskMoment (Fintype.card κ) a σ F2 := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hl0 : 0 ≤ Real.pi * a * (a - 1) / σ ^ 2 := by
    have := Real.pi_pos; have : (0 : ℝ) ≤ a - 1 := by linarith
    positivity
  have h := sum_exp_sq_le (κ := κ) he (fun j => (s j : ℝ)) hl0 hs hl
  have hc : (0 : ℝ) < Fintype.card (κ → ι → Ω) := by exact_mod_cast Fintype.card_pos
  rw [binMat, Ex_map]
  simp only [Ex, uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => (Real.exp_pos _).le, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [inv_mul_le_iff₀ hc]
  simpa [sqNorm, mulVec, dotProduct] using h

/-- `f k x z` is the probability of the event given the key, the challenge and the published
`z`. It vanishes unless `‖s k‖² ≤ F2`. -/
theorem challenge_pow_le (he : IsBin1 e) {σ F2 : ℝ} (hσ : 0 < σ) {a : ℕ} (ha : 1 ≤ a)
    (hl : Real.pi * a * (a - 1) / σ ^ 2 * F2 < 1) (K : PMF Key) (s : Key → ι → ℤ)
    (μ : PMF X) (R : X → Matrix κ ι ℤ) (hR : μ.map R = binMat e κ ι)
    {f : Key → X → (κ → ℤ) → ℝ≥0∞} (hf : ∀ k x z, f k x z ≤ 1)
    (hs : ∀ k x z, f k x z ≠ 0 → sqNorm (s k) ≤ F2) :
    (Ex K fun k => Ex μ fun x => Ex (mask κ σ) fun y => f k x (R x *ᵥ s k + y)) ^ a ≤
      maskMoment (Fintype.card κ) a σ F2 *
        (Ex K fun k => Ex μ fun x => Ex (mask κ σ) (f k x)) ^ (a - 1) := by
  rw [← Ex_const K (maskMoment _ a σ F2)]
  refine Ex_pow_le K ha fun k => ?_
  by_cases hk : sqNorm (s k) ≤ F2
  · refine (Ex_pow_le μ ha fun x => shift_pow_le hσ ha (R x *ᵥ s k) (hf k x)).trans ?_
    gcongr
    have := Ex_exp_le (κ := κ) he ha hl (s k) hk
    rwa [← hR, Ex_map] at this
  · have : ∀ x z, f k x z = 0 := fun x z => by_contra fun h => hk (hs _ _ _ h)
    simp [this, Ex_const, zero_pow (by omega : a ≠ 0)]

/-- The same with the sampler `D` and the loss as a number. -/
theorem challenge_loss (he : IsBin1 e) {a L : ℕ} {σ2 F2 c : ℚ}
    (h : lossOk (Fintype.card κ) a L σ2 F2 c = true) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : (σ2 : ℝ) ≤ σ ^ 2) {D : PMF (κ → ℤ)} {C δ : ℝ≥0∞} (hD : Approx C δ D (mask κ σ))
    (K : PMF Key) (s : Key → ι → ℤ) (μ : PMF X) (R : X → Matrix κ ι ℤ)
    (hR : μ.map R = binMat e κ ι) {f : Key → X → (κ → ℤ) → ℝ≥0∞} (hf : ∀ k x z, f k x z ≤ 1)
    (hs : ∀ k x z, f k x z ≠ 0 → sqNorm (s k) ≤ F2) :
    (Ex K fun k => Ex μ fun x => Ex D fun y => f k x (R x *ᵥ s k + y)) ≤
      C * (ENNReal.ofReal c *
        max (Ex K fun k => Ex μ fun x => Ex (mask κ σ) (f k x)) (2 ^ L)⁻¹) + δ := by
  obtain ⟨ha, hl, hM⟩ := lossOk_spec h hσ
  refine le_trans ?_ (add_le_add_left (mul_le_mul_right
    (le_mul_max ha (challenge_pow_le he hσ0 ha hl K s μ R hR hf hs) hM) C) δ)
  rw [mul_comm, ← Ex_mul_const, ← Ex_const K δ, ← Ex_add]
  refine Ex_mono _ fun k => ?_
  rw [← Ex_mul_const, ← Ex_const μ δ, ← Ex_add]
  exact Ex_mono _ fun x => (hD _ fun _ => hf _ _ _).trans (by rw [mul_comm])

end Sylvanite.Math.Renyi
