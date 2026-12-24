import RimeEarned.Statement.Any
import Fips204.ReadsOn.Statement
/-! # Rime with earned responses where SampleInBall reads on

The bounds hold for every run that agrees with the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace RimeEarned.ReadsOn
open Common RimeCapped AnySet _root_.ReadsOn
open RimeCapped.Any (Keyed)

/-- The program whose chance is `AnySet.chance`. -/
def game {G : Sharing} {U : Type} (pr : Price) (D : Any.Draws G) (late : Bool) (cp : ℕ) (w : Win) (𝒜 : AnySet.Attacker D U) : P Prop :=
  aside (V' := Two (Any.Cell.Ans D) Keyed.Ans) (fun | .inl c => c.law D | .inr c => c.law) (AnySet.play pr D late cp w 𝒜)
/-- The step, for q calls of the hashes and n other moves. A move costs at most 2 K + 2 calls of H, and the last test 7. -/
def Step : Prop := ∀ (G : Sharing) (U : Type) pr (D : Any.Draws G) late cp w (𝒜 : AnySet.Attacker D U) (q n : ℕ), AnySet.Counted D 𝒜 q n →
  AnySet.chance pr D late cp w 𝒜 = Pr (game pr D late cp w 𝒜) ∧
  _root_.ReadsOn.Within alone (game pr D late cp w 𝒜) (AnySet.chance pr D late cp w 𝒜 + (q + (2 * G.ρ.K + 2) * n + 7 : ℕ) / 2 ^ 425)
/-- The bounds of `AnySet.Unforgeable`. -/
def Lead : Prop := ∀ G κ ℓ, Any.Fit G κ ℓ → ∀ pr cp, Earned G.ρ pr cp → ∀ D : Any.Draws G, D.Near κ → ∀ (U : Type) w (𝒜 : AnySet.Attacker D U) (q n : ℕ),
  AnySet.Counted D 𝒜 q n → let B := Any.front D (AnySet.toCounts pr D 𝒜); let target := World.rom.stmsis65 (Any.toTarget D B)
    let s : ℝ := (q + (2 * G.ρ.K + 2) * n + 7 : ℕ) / 2 ^ 425
    _root_.ReadsOn.Within alone (game pr D false cp w 𝒜) (Any.bound (G := G) κ ℓ w q (pr.cap * n) (Any.keyTerm D w B) target + s) ∧ (¬ G.stock →
      _root_.ReadsOn.Within alone (game pr D false cp w 𝒜)
        (Any.bound (G := G) κ ℓ w q (pr.cap * n) ((1 + 1 / 2 ^ 14) * Any.continuousTerm D w B) target + s))
end RimeEarned.ReadsOn
