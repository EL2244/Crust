import Gyre.Keyed.Proof.Rare
import Gyre.Keyed.Proof.Service
/-! # From the steps to the claims -/
noncomputable section
namespace Gyre.Keyed
open Common Gyre.Circuit Gyre.Engine Classical Finset
open scoped BigOperators

variable {Γ : Suite}
theorem deep_split {p : Setup} {π : Primitives} (enc H E) (𝒜 : Adversary p π) (A B : _ → Full p π → Prop) :
    deepChance enc Γ H E 𝒜 (fun y m => A y m ∨ B y m) ≤
      deepChance enc Γ H E 𝒜 (fun y m => A y m ∧ ¬ B y m) + deepChance enc Γ H E 𝒜 B := by
  simp only [deepChance, pr_closed, dist_bind, dist_sample, dist_pure, mean_bind, mean_pure]
  refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)
    (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _) ?_
  simp only [← mean_add]
  exact mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ => mean_mono _ fun _ _ =>
    (ind_mono fun h => by tauto).trans (ind_or_le _ _)
theorem mimics_of (h₁ : Relabels Γ) (h₂ : Follows Γ) : Mimics Γ := fun p π enc H E 𝒜 NG N Q a ok t r i c l => by
  have := h₁ p π enc H E 𝒜 NG N Q a ok t r i c l; have := h₂ p π enc H E 𝒜 NG N Q a ok t r i c l
  have := rare Γ p π enc H E 𝒜 NG N Q a ok t r i c l
  have := deep_split (Γ := Γ) enc H E 𝒜 (fun y m => Wins H E NG N y m.shadow.state) fun _ m => m.Bad
  dsimp only at *; linarith
theorem hides_of (h₁ : Splits Γ) (h₂ : Conceals Γ) (h₃ : Scrubs Γ) (h₄ : Redraws Γ) (h₅ : Mimics Γ) : Hides Γ :=
  fun p π enc H E 𝒜 NG N Q a ok t r i c l => by
  have := h₁ p π enc H E 𝒜 NG N Q a ok t r i c l; have := h₂ p π enc H E 𝒜 NG N Q a ok t r i c l
  have := h₃ p π enc H E 𝒜 NG N Q a ok t r i c l; have := h₄ p π enc H E 𝒜 NG N Q a ok t r i c l
  have := h₅ p π enc H E 𝒜 NG N Q a ok t r i c l
  refine ⟨?_, counts Γ p π enc H E 𝒜 NG N Q a ok t r i c l⟩
  rw [guesses, add_div]; dsimp only at *; linarith
theorem unforgeable_of (h : Hides gyre) (e : Engine.Unforgeable) : Unforgeable := fun p π _ enc H E 𝒜 NG N Q a L ok t r i c l hL => by
  obtain ⟨h₁, h₂⟩ := h p π enc H E 𝒜 NG N Q a ok t r i c l
  have h₃ := e p H E _ NG N _ a L ok h₂ hL
  have h₄ := provides p.N π p.C (client enc gyre H E NG N 𝒜)
  have : ((Q + p.N * a : ℕ) + p.N * a : ℝ) = Q + 2 * p.N * a := by push_cast; ring
  dsimp only at *; rw [this] at h₃; linarith
end Gyre.Keyed
