import Ogive.Statement.Three.Bound
import Fips204.ReadsOn.Statement
/-! # Ogive where SampleInBall reads on

The bound holds for every game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace Ogive.ReadsOn
open Common _root_.ReadsOn Three

/-- The place of H among the game's oracles. -/
def hash {Γ : Setting} : HashAt (Ora.law (f := .three) (Γ := Γ)) :=
  ⟨Sum.isLeft, fun | .inl _, o => o | .inr _, _ => 0, fun | .inl _, _ => PMF.map_id _ | .inr _, e => nomatch e⟩
/-- The step, for each goal and for classical and quantum adversaries with n moves. The game makes at most 1,024 calls of H for each move. -/
def Step : Prop := ∀ (Γ : Setting) (new : Goal .three Γ) (𝒜 : Adversary Γ) (v : Gains) (n : ℕ), v.Bounds Sum.isLeft 𝒜 → Sends Sum.isLeft 𝒜 n →
  WithinGames (game new) hash Sum.isLeft 𝒜 ((game new).chance 𝒜 + max 0 (v.search 1 (1024 * (n + 2)) (1 / 2 ^ 425)))
/-- The bound of `Three.Unforgeable`. -/
def Lead : Prop := ∀ (Γ : Setting) κ δ, Fit Γ.ρ κ → Near Γ δ → ∀ (𝒜 : Adversary Γ) q n, Counted 𝒜 q n → WithinGames (game Unopened) hash Sum.isLeft 𝒜
  (bound Γ κ δ (hashes q n) (keyTerm (front 𝒜)) (targetTerm (front 𝒜)) + (q + 1024 * (n + 2) : ℕ) / 2 ^ 425)
/-- The answers that count as short are those of H. -/
def Marks : Prop := ∀ (Γ : Setting) y o, o ∈ (hash (Γ := Γ)).short (.inl y) ↔ o ∈ Fips204.LongBall.short
end Ogive.ReadsOn
