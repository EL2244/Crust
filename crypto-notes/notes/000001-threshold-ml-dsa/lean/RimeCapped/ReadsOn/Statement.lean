import RimeCapped.Statement.Bound
import Fips204.ReadsOn.Statement
/-! # Rime under two counts where SampleInBall reads on

The bounds hold for each run that agrees with the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace RimeCapped.ReadsOn
open Common _root_.ReadsOn

/-- The program whose chance is `RimeCapped.chance`. -/
def game {ρ : Row} (D : Draws ρ) (i : Fin ρ.T) (w : Win) (𝒜 : Adversary D) : P Prop :=
  aside (V' := Two (Cell.Ans D) fun _ => Dig) (fun | .inl c => c.law D | .inr _ => unif Dig) (play D i w 𝒜)
/-- The step, for q calls of the hashes and n other moves. A move costs at most 2 K + 2 calls of H, and the last test 7. -/
def Step : Prop := ∀ (ρ : Row) (D : Draws ρ) i w (𝒜 : Adversary D) (q n : ℕ), Counted D 𝒜 q n →
  chance D i w 𝒜 = Pr (game D i w 𝒜) ∧ _root_.ReadsOn.Within alone (game D i w 𝒜) (chance D i w 𝒜 + (q + (2 * ρ.K + 2) * n + 7 : ℕ) / 2 ^ 425)
/-- The bound of `RimeCapped.Unforgeable`. -/
def Lead : Prop := ∀ ρ κ, Fit ρ κ → ∀ D : Draws ρ, D.Near κ → ∀ i w (𝒜 : Adversary D) (q n : ℕ), Counted D 𝒜 q n →
  _root_.ReadsOn.Within alone (game D i w 𝒜) (bound κ D w q n (keyTerm D w (front D i 𝒜)) (World.rom.stmsis65 (toTarget D (front D i 𝒜))) +
    (q + (2 * ρ.K + 2) * n + 7 : ℕ) / 2 ^ 425)
end RimeCapped.ReadsOn
