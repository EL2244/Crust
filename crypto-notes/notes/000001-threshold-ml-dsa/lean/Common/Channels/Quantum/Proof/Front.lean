import Common.Channels.Quantum.Proof.Kinds
import Common.Channels.Proof.Assemble
/-! # The first steps, as in the classical claim: keys, the PRF, and digests

These hold for any program in the adversary's place, and so for a quantum adversary's shadow. -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}

/-- The real game is at most the PRF and digest terms and the parties' code on random streams. -/
theorem front (M : Model P.onBoard) (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α)
    (v₀ : Γ.View) : (wired M).adv E C win.onWire A ≤ prfMany E Γ.F (toPrf (openGame M C win A)) +
      collision E (fun v => pure (Γ.digest v)) (toCollision (openGame M C win A) v₀) +
      (chance E (realCore (· ∈ C)) .init (around M C win A)).toReal := by
  have d := digests (Γ := Γ) E (openGame M C win A) v₀
  have g := glueReal E C M win A
  rw [show (wired M).adv E C win.onWire A = _ from glueKeys M E C win A, prfMany]
  have e : E.Pr (aside (fun _ => unif Γ.Stream) (openGame M C win A)) =
      (chance E (realCore (· ∈ C)) .init (around M C win A)).toReal := by
    rw [Env.Pr, g]
  linarith
end Common.Channels.Quantum
