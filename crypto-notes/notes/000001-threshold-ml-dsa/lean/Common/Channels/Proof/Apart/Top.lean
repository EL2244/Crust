import Common.Channels.Proof.Apart.GlueSplit
import Common.Channels.Proof.Apart.Calls
import Common.Channels.Proof.Bound
/-! # The claim for cut sides, from its parts -/
noncomputable section
namespace Common.Channels.Apart
open Classical Common.Threshold
open scoped ENNReal
theorem realizes_of
    (hS : ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id) (Γ : Suite ρ) (E : Env O RO), Stops E Γ)
    (hR : ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id) (Γ : Suite ρ) (E : Env O RO), Remade E Γ)
    (hU : ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id) (Γ : Suite ρ) (E : Env O RO), Unseen E Γ)
    (hI : ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ) (Γ : Suite ρ)
      (M : Model P.onBoard) (E : Env O RO) C win (A : Cutter P Γ α), GlueIdeal M E C win A) : Realizes := by
  intro τ _ O α RO ρ P Γ M E C win A n q b B
  obtain ⟨b₁, b₂, b₃⟩ := glueBudget M C win A n q b B
  have core := (glueSplit M E C win A).trans ((hS τ O RO ρ Γ E _ _ n b₁).trans (add_le_add_left ((hR τ O RO ρ Γ E _ _).trans
    ((coreBound E _ _ _ n b₂ b₃).trans (add_le_add_left ((hU τ O RO ρ Γ E _ _).trans (hI τ O α RO ρ P Γ M E C win A b B.acts)) _))) _))
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) (X : Type) [Fintype X] [Nonempty X] : x / Fintype.card X ≠ ⊤ := ENNReal.div_ne_top hx (by simp)
  have f0 := fin n (by finiteness) Γ.Tag
  have f1 := fin (n * ρ.N) (by finiteness) Γ.Tag
  have f2 := fin (2 * ((q + n * (b + ρ.N) : ℕ) : ℝ≥0∞) ^ 2) (by finiteness) Γ.Rnd
  have f3 := fin (2 * ((q + n * (b + ρ.N) : ℕ) : ℝ≥0∞) ^ 2) (by finiteness) Γ.Fp
  have f4 := ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top (E.law (M.game C win.onBoard (simulator b A))) True,
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨f1, f2⟩, f3⟩⟩
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨f4, f0⟩) core
  rw [ENNReal.toReal_add f4 f0, ENNReal.toReal_add (PMF.apply_ne_top _ _) (by finiteness), ENNReal.toReal_add (by finiteness) f3,
    ENNReal.toReal_add f1 f2] at r
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at r
  rw [guesses]
  push_cast at r
  exact r
end Common.Channels.Apart
