import Sylvanite.Proof.Math.Renyi.Challenge
import Sylvanite.Spec.Games

/-! The Renyi step in the form that one-more unforgeability uses. -/

namespace Sylvanite.Math.Renyi

open ENNReal Projection Privacy PMF Matrix

theorem Ex_comm {α β} (p : PMF α) (q : PMF β) (f : α → β → ℝ≥0∞) :
    (Ex p fun a => Ex q fun b => f a b) = Ex q fun b => Ex p fun a => f a b := by
  simp only [Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

variable {Ω ι κ : Type} [Fintype Ω] [Nonempty Ω] [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ] {e : Ω → ℤ}

/-- If the published value is `red (R s + y)`, with `R` a Bin_1 matrix read from the challenge,
`s` the witness's coefficients and `y` the mask, then the simulator may publish `red z` for a
Gaussian `z`. -/
theorem pkHides (S : Suite) (X : S.pk.Sim) (he : IsBin1 e) {a L : ℕ} {σ2 F2 c : ℚ}
    (h : lossOk (Fintype.card κ) a L σ2 F2 c = true) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : (σ2 : ℝ) ≤ σ ^ 2) (y : S.pk.Mask → κ → ℤ) {C δ : ℝ≥0∞}
    (hD : Approx C δ (S.DpkMask.map y) (mask κ σ))
    (R : X.Chal → Matrix κ ι ℤ) (hR : X.Dchal.map R = binMat e κ ι)
    (s : S.P.PkWit → ι → ℤ) (hs : ∀ w, S.cert w → sqNorm (s w) ≤ F2) (red : (κ → ℤ) → X.Z)
    (hproj : ∀ pk A w, S.HonPk pk A w → ∀ m ∈ S.DpkMask.support, ∀ ρ,
      X.proj pk A w m ρ = red (R ρ *ᵥ s w + y m)) :
    S.PkHides X ((mask κ σ).map red)
      fun p => C * (ENNReal.ofReal c * max p (2 ^ L)⁻¹) + δ := by
  intro K f hf hk
  have := challenge_loss he h hσ0 hσ hD K (fun k => s k.2.2.wit) X.Dchal R hR
    (f := fun k ρ z => f k ρ (red z)) (fun _ _ _ => hf _ _ _) fun k ρ z h0 => hs _ (hk k ρ _ h0).2
  simp only [Ex_map] at this ⊢
  refine le_trans (Ex_mono K fun k => ?_) this
  rw [Ex_comm]
  refine Ex_mono _ fun ρ => ENNReal.tsum_le_tsum fun m => ?_
  dsimp only
  by_cases hm : m ∈ S.DpkMask.support
  · by_cases h0 : f k ρ (X.proj k.1 k.2.1 k.2.2.wit m ρ) = 0
    · simp [h0]
    · rw [hproj _ _ _ (hk k ρ _ h0) m hm]
  · simp [(PMF.apply_eq_zero_iff _ _).2 hm]

/-- The loss function of `pkHides` is monotone. -/
theorem loss_mono (C c δ ε : ℝ≥0∞) : Monotone fun p => C * (c * max p ε) + δ :=
  fun _ _ h => by dsimp only; gcongr

end Sylvanite.Math.Renyi
