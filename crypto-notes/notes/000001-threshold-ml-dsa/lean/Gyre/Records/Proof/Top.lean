import Gyre.Records.Proof.Mimic
import Gyre.Records.Proof.Service
/-! # From the steps to the claims -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Suite gyre)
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
theorem mimics_of (h₁ : Relabels Γ) (h₂ : Rare Γ) (h₃ : Follows Γ) : Mimics Γ := fun p π enc H E 𝒜 NG N Q a ok => by
  have := h₁ p π enc H E 𝒜 NG N Q a ok; have := h₂ p π enc H E 𝒜 NG N Q a ok; have := h₃ p π enc H E 𝒜 NG N Q a ok
  have := deep_split (Γ := Γ) enc H E 𝒜 (fun y m => Wins H E NG N y m.shadow.state) fun _ m => m.Bad
  dsimp only at *; linarith
theorem hides_of (h₁ : Splits Γ) (h₂ : Conceals Γ) (h₃ : Scrubs Γ) (h₄ : Redraws Γ) (h₅ : Mimics Γ) (h₆ : Counts Γ) : Hides Γ :=
  fun p π enc H E 𝒜 NG N Q a ok => by
  have := h₁ p π enc H E 𝒜 NG N Q a ok; have := h₂ p π enc H E 𝒜 NG N Q a ok; have := h₃ p π enc H E 𝒜 NG N Q a ok
  have := h₄ p π enc H E 𝒜 NG N Q a ok; have := h₅ p π enc H E 𝒜 NG N Q a ok
  refine ⟨?_, h₆ p π enc H E 𝒜 NG N Q a ok⟩
  rw [guesses, add_div]; dsimp only at *; linarith
/-- From the real service to the ideal game, with the terms of the primitives. -/
theorem toIdeal (h : Hides Γ) (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] (enc H E) (𝒜 : Adversary p π) (NG N Q a : ℕ)
    (ok : Fair p π enc 𝒜 Q a) : chance p.C False (client enc Γ H E NG N 𝒜) ≤
      (World.plain H E).Pr (Reshare.game Γ H E NG N (simulator enc Γ H E 𝒜)) + linkTerms (client enc Γ H E NG N 𝒜) + guesses p π Q a := by
  have h₁ := (h p π enc H E 𝒜 NG N Q a ok).1
  have h₂ := provides p.N π p.C (client enc Γ H E NG N 𝒜)
  rw [linkTerms]; linarith
theorem unforgeable_of (h : Hides gyre) (e : Reshare.Unforgeable) : Unforgeable := fun p π _ enc H E 𝒜 NG N Q a L ok hL => by
  have h₁ := toIdeal h p π enc H E 𝒜 NG N Q a ok
  have h₂ := e p H E _ NG N _ a L (h p π enc H E 𝒜 NG N Q a ok).2 hL
  have : ((Q + p.N * a : ℕ) + p.T * a : ℝ) = Q + (p.N + p.T) * a := by push_cast; ring
  dsimp only at *; rw [this] at h₂; linarith
end Gyre.Records
