import Gyre.Records.Proof.GiversWider
/-! # The chance of either event on a newcomer's share or on the key -/
noncomputable section
namespace Gyre.Records.Givers
open Common Classical
open Gyre.Engine (Setup Suite)
variable {p : Setup} {π : Primitives}

theorem union (enc : Text p π → Bytes) (Γ H E) (φ ψ : State p π → Prop) (𝒜 : Adversary p π) (ideal : Prop) :
    chance p.C ideal (watched enc Γ H E (fun s => φ s ∨ ψ s) 𝒜) ≤
      chance p.C ideal (watched enc Γ H E φ 𝒜) + chance p.C ideal (watched enc Γ H E ψ 𝒜) := by
  simp only [chance, watched, Gyre.Keyed.pr_closed, Gyre.Keyed.dist_bind, mean_bind, serve_map, Functor.map_map, Gyre.Keyed.dist_map, mean_map]
  have a := fun (χ : State p π → Prop) => mean_ne_top (Gyre.Keyed.dist (seeds π)) (g := fun z => mean (Gyre.Keyed.dist
    ((aside In.law ((𝒜 z.public).serve (answer enc Γ H E) ⟨[], [], [], []⟩)).serve (service p.C ideal ideal z) Book.empty)) fun r => ind (χ r.1.2))
    fun _ => mean_ind_le_one _ _
  rw [← ENNReal.toReal_add (a φ) (a ψ)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨a φ, a ψ⟩) ?_
  rw [← mean_add]
  refine mean_mono _ fun _ _ => ?_
  rw [← mean_add]
  refine mean_mono _ fun r _ => ?_
  by_cases h : φ r.1.2 <;> by_cases g : ψ r.1.2 <;> simp [ind, h, g]
theorem joined_of {Γ : Suite} (h₁ : TrueShare Γ) (h₂ : KeepsKey Γ) : Joined Γ := fun p π _ enc H E 𝒜 Q a F => by
  have := union enc Γ H E (State.Unbacked Γ H E) (State.Loses E) 𝒜 False
  have := h₁ p π enc H E 𝒜 Q a F
  have := h₂ p π enc H E 𝒜 Q a F
  dsimp only at *
  linarith
end Gyre.Records.Givers
