import Common.Threshold.Refused.Proof.BearingChannels
import Common.Channels.Quantum.Proof.SolversMain
/-! # The same for quantum adversaries -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Common Common.Threshold Common.Threshold.Refused.Proof
def ForgeriesBorn : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id) (level : Fin 5)
  (n q d h b : ℕ) (v₀ : Γ.View) (z : (τ.Id → P.State) × P.onBoard.Shared),
  let Holds {α : Type} (real : Goal (Real P Γ) α) (ideal : Goal P.onBoard α) : Prop := ∀ 𝒜 : Attacker P Γ α,
    𝒜.Caps quantumMove 1 q d h → Budget P Γ 𝒜 n b →
    Near ((wired M).adv (.random ν) C real 𝒜.shadow - solved M C (.random ν) (onLog ideal z) 𝒜.shadow v₀)
      (M.adv (.random ν) C ideal (simulator b 𝒜.shadow)) (root Γ n q d h b) (extra Γ n q d h b)
  Holds ((wired M).bearing.unapproved level) (M.bearing.unapproved level) ∧
  Holds ((wired M).bearing.unanswered level) (M.bearing.unanswered level) ∧
  Holds ((wired M).bearing.unreleased level) (M.bearing.unreleased level) ∧
  ∀ K : Marking P.onBoard, Holds ((wired M).bearing.strong (realMarks K) level) (M.bearing.strong K level)
theorem forgeries_ofBorn (real : Realizes) : ForgeriesBorn := fun τ _ O RO ρ P Γ M ν C level n q d h b v₀ z => by
  have u := forgeries_of real τ O RO ρ P Γ M.bearing ν C level n q d h b v₀ z
  simp only [show wired (Γ := Γ) M.bearing = (wired M).bearing from rfl, adv_bearing] at u
  exact u
end Common.Channels.Quantum
