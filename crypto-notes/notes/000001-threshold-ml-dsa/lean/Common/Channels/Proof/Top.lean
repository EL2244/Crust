import Common.Channels.Proof.GlueBudget
/-! # The claim from its six parts -/
noncomputable section
namespace Common.Channels
open Classical Common.Threshold
open scoped ENNReal
theorem realizes_of
    (hD : ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id) (Γ : Suite ρ) (E : Env O RO),
      Digests (Γ := Γ) E)
    (hI : ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ) (Γ : Suite ρ)
      (M : Model P.onBoard) (E : Env O RO) C win (A : Adversary (Real P Γ) α), GlueIdeal M E C win A)
    (hC : ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id) (Γ : Suite ρ) (E : Env O RO),
      CoreBound E Γ) : Realizes := by
  intro τ _ O α RO ρ P Γ M E C win A n q b v₀ B D
  have bud := glueBudget M C win A n q b B
  have core := (glueReal E C M win A).trans_le ((hC τ O RO ρ Γ E _ _ _ n bud.1 bud.2).trans
    (add_le_add_left (hI τ O α RO ρ P Γ M E C win A b B.acts) _))
  have fin (x : ℝ≥0∞) (hx : x ≠ ⊤) (X : Type) [Fintype X] [Nonempty X] : x / Fintype.card X ≠ ⊤ :=
    ENNReal.div_ne_top hx (by simp)
  have f1 := fin (n * ρ.N) (by finiteness) Γ.Tag
  have f2 := fin (2 * ((q + n * (b + ρ.N) : ℕ) : ℝ≥0∞) ^ 2) (by finiteness) Γ.Rnd
  have f3 := fin (2 * ((q + n * (b + ρ.N) : ℕ) : ℝ≥0∞) ^ 2) (by finiteness) Γ.Fp
  have r := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, by finiteness⟩) core
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (by finiteness), ENNReal.toReal_add (by finiteness) f3,
    ENNReal.toReal_add f1 f2] at r
  simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at r
  have d := hD τ O RO ρ Γ E D v₀
  rw [show (wired M).adv E C win.onWire A = _ from glueKeys M E C win A, prfMany, guesses]
  push_cast at r
  change E.Pr (aside _ D) ≤ M.adv E C win.onBoard (simulator b A) + _ at r
  linarith
end Common.Channels
