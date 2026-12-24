import Common.Threshold.Refused.Proof.Bearing
import Common.Channels.Main
/-! # The model that bears all corrupt parties, under the compiler of channels -/
noncomputable section
namespace Common.Threshold.Refused.Proof
open Classical Common Common.Threshold Common.Channels
variable {τ : Types} {O α : Type} {RO : O → Type}
theorem game_bearing {S : Scheme τ O RO} (M : Model S) (C) (win : Goal S α) (A) : M.bearing.game C win A = M.game C win A := by
  simp only [Model.game, Model.play, answer_bearing]
end Common.Threshold.Refused.Proof
namespace Common.Channels
open Classical Common Common.Threshold Common.Threshold.Refused.Proof
section
variable {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  (M : Model P.onBoard) (w : Log (Real P Γ))
theorem protects_eqBorn : (wired M).bearing.Protects w = M.bearing.Protects (plain w) := protects_eq M.bearing w
theorem new_eqBorn : (wired M).bearing.New w = M.bearing.New (plain w) := new_eq M.bearing w
theorem valid_eqBorn (l f) : (wired M).bearing.valid w l f = M.bearing.valid (plain w) l f := valid_eq M.bearing w l f
end
/-- Forgeries, for the goals of the model that bears all corrupt parties. -/
def ForgeriesBorn : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (E : Env O RO) (C : Finset τ.Id) (level : Fin 5)
  (n q b : ℕ) (v₀ : Γ.View) (z : (τ.Id → P.State) × P.onBoard.Shared),
  (∀ A : Adversary (Real P Γ) (Forgery τ), Budget P Γ A n q b →
    (wired M).adv E C ((wired M).bearing.unapproved level) A ≤
      M.adv E C (M.bearing.unapproved level) (simulator b A) + price M E C (onLog (M.bearing.unapproved level) z) A n q b v₀ ∧
    (wired M).adv E C ((wired M).bearing.unanswered level) A ≤
      M.adv E C (M.bearing.unanswered level) (simulator b A) + price M E C (onLog (M.bearing.unanswered level) z) A n q b v₀ ∧
    (wired M).adv E C ((wired M).bearing.unreleased level) A ≤
      M.adv E C (M.bearing.unreleased level) (simulator b A) + price M E C (onLog (M.bearing.unreleased level) z) A n q b v₀) ∧
  ∀ (K : Marking P.onBoard) (A : Adversary (Real P Γ) (Forgery τ × τ.Sig)), Budget P Γ A n q b →
    (wired M).adv E C ((wired M).bearing.strong (realMarks K) level) A ≤
      M.adv E C (M.bearing.strong K level) (simulator b A) + price M E C (onLog (M.bearing.strong K level) z) A n q b v₀
theorem forgeriesBorn : ForgeriesBorn := fun τ _ O RO ρ P Γ M E C level n q b v₀ z => by
  have h := forgeries τ O RO ρ P Γ M.bearing E C level n q b v₀ z
  simp only [show wired (Γ := Γ) M.bearing = (wired M).bearing from rfl, adv_bearing] at h
  exact h
end Common.Channels
