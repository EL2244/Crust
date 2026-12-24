import Ogive.Statement.Rows
import Ogive.Statement.Adaptive.Three
import Ogive.Statement.Adaptive.Pairs
/-! # Adaptive corruption: the claims

The adversary may corrupt one party at any time. The order of reading is Adaptive/Base, Adaptive/Three, Adaptive/Pairs and this file. A reduction guesses the party u: the
corrupt one, else one that fits the win or approved the message, else any. So the bound is a sum of N static bounds.

*What is ideal.* Signing needs no erasure, since all that a keeper drops follows from requests, cells and kits. The key and the pools with kits stay ideal, as in the static
games. So a corruption inside key generation or inside the making of a pool is outside the model, and their bytes never show, also after a later corruption. That the real
ones have this ideal form then is not claimed.

*Beside proofs/ogive.md.* The reduction runs the code of u, so Q_h is q + 2^14 n + 2^13, up to twice the static count. Values that a party computed and dropped cost
the adversary calls after a corruption, up to 2^13 n more in q. With no party corrupt, the claims do not cover a message on which, for each party u, some list lacks only the
answer of u, unless fewer than T parties approved it. -/
noncomputable section
namespace Ogive
open Classical Finset Function Common
variable {slots : Bool} {Γ : Setting}

namespace Three.Adaptive
/-- **The guess.** Both wins have at most the sum over u of the chances of the static game beside u. -/
def Guess : Prop := ∀ (Γ : Setting) (𝒜 : Adversary Γ),
  (game Adaptive.Unopened).chance 𝒜 ≤ ∑ u, (Three.game Unopened).chance (guess u 𝒜) ∧
  (2 ≤ Γ.T → (game Adaptive.Unapproved).chance 𝒜 ≤ ∑ u, (Three.game Unapproved).chance (guess u 𝒜))
/-- The reduction adds at most 2^13 calls for each move, and it sends at most one move for each. -/
def Costs : Prop := ∀ (Γ : Setting) (𝒜 : Adversary Γ) q n u, Counted 𝒜 q n → Counted (guess u 𝒜) (q + 2 ^ 13 * n) n
/-- The sum of the N bounds of Theorem 1. -/
def total (κ : Choice) (δ : Errors) (𝒜 : Adversary Γ) (q n : ℕ) : ℝ :=
  ∑ u, bound (Γ.beside u) κ δ (hashes (q + 2 ^ 13 * n) n) (keyTerm (front (guess u 𝒜))) (targetTerm (front (guess u 𝒜)))
/-- **Theorem 1, for adaptive corruption.** -/
def Unforgeable : Prop := ∀ (Γ : Setting) κ δ, Fit Γ.ρ κ → Near Γ δ → ∀ (𝒜 : Adversary Γ) q n, Counted 𝒜 q n →
  (game Adaptive.Unopened).chance 𝒜 ≤ total κ δ 𝒜 q n ∧ (2 ≤ Γ.T → (game Adaptive.Unapproved).chance 𝒜 ≤ total κ δ 𝒜 q n)
/-- **The same in numbers.** On the rows 1 to 12, let x be a level of 2^-204 or more for the sum of the two advantages at each guess. Then both wins have at most N times
the figure of the static game, at Q_h = hashes (q + 2^13 n) n. -/
def InNumbers : Prop := ∀ r ∈ rows, ∀ Γ : Setting, Γ.At r.ρ → Γ.Qa ≤ 2 ^ 70 → ∀ (𝒜 : Adversary Γ) q n, Counted 𝒜 q n →
  ∀ x : ℝ, 1 / 2 ^ 204 ≤ x → (∀ u, keyTerm (front (guess u 𝒜)) + targetTerm (front (guess u 𝒜)) ≤ x) →
    let figure : ℝ := frontTerm (hashes (q + 2 ^ 13 * n) n) + (Γ.Qa / 2 ^ 195 + 1 / 2 ^ 218) + 2 ^ (r.lost / 100 : ℝ) * x
    (game Adaptive.Unopened).chance 𝒜 ≤ Γ.N * figure ∧ (2 ≤ Γ.T → (game Adaptive.Unapproved).chance 𝒜 ≤ Γ.N * figure)
/-- A call of the static game as a call of the adaptive one, and an adversary of the static game, which corrupts u before all else. -/
def lift : (c : Ora .three Γ ⊕ Move Γ) → Prog (Ora .three Γ ⊕ Act Γ) (Reply Γ) (Three.Reply Γ c)
  | .inl z => call (R := Reply Γ) (.inl z)
  | .inr (.deal rest) => Option.map (· Γ.u) <$> call (R := Reply Γ) (.inr (.deal rest))
  | .inr m => call (R := Reply Γ) (.inr (.move m))
def early (B : Three.Adversary Γ) : Adversary Γ := fun a => call (R := Reply Γ) (.inr (.corrupt Γ.u)) >>= fun _ => (B a).via lift
/-- The adaptive game is no weaker than the static one. -/
def Covers : Prop := ∀ (Γ : Setting) (B : Three.Adversary Γ),
  (Three.game Unopened).chance B ≤ (game Adaptive.Unopened).chance (early B) ∧
  (Three.game Unapproved).chance B ≤ (game Adaptive.Unapproved).chance (early B)
end Three.Adaptive

namespace Pairs.Adaptive
/-- **The guess.** Both wins have at most the sum over u of the chances of the static game beside u. -/
def Guess : Prop := ∀ slots (Γ : Setting) (𝒜 : Adversary slots Γ),
  (game Adaptive.Unopened).chance 𝒜 ≤ ∑ u, (Pairs.game Unopened).chance (guess u 𝒜) ∧
  (2 ≤ Γ.T → (game Adaptive.Unapproved).chance 𝒜 ≤ ∑ u, (Pairs.game Unapproved).chance (guess u 𝒜))
/-- The reduction adds at most 2^13 calls for each move, and it sends at most one move for each. -/
def Costs : Prop := ∀ slots (Γ : Setting) (𝒜 : Adversary slots Γ) q n u, Counted 𝒜 q n → Counted (guess u 𝒜) (q + 2 ^ 13 * n) n
/-- The sum of the N bounds of Theorem 2. -/
def total (α δp δn : ℝ) (𝒜 : Adversary slots Γ) (q n : ℕ) : ℝ := let Qh := hashes (q + 2 ^ 13 * n) n
  ∑ u, (frontTerm Qh n + coreBound (Γ.beside u) α δp δn Qh (keyTerm (front (guess u 𝒜))) (targetTerm (front (guess u 𝒜))))
/-- **Theorem 2, for adaptive corruption.** -/
def Unforgeable : Prop := ∀ slots (Γ : Setting) K α δp δn, (Γ.ρ, K) ∈ rows → 2 ≤ α → Γ.D.Near Γ.ρ δp δn →
  ∀ (𝒜 : Adversary slots Γ) q n, Counted 𝒜 q n →
    (game Adaptive.Unopened).chance 𝒜 ≤ total α δp δn 𝒜 q n ∧ (2 ≤ Γ.T → (game Adaptive.Unapproved).chance 𝒜 ≤ total α δp δn 𝒜 q n)
/-- **The same in numbers.** On the rows 13 to 16, let key and target be 0 or more and bound the two advantages at each guess. Then both wins have at most N times the figure of the
static game, at Q_h = hashes (q + 2^13 n) n. -/
def InNumbers : Prop := ∀ r ∈ rows, ∀ slots (Γ : Setting), Γ.At r.1 → Γ.Qa ≤ 2 ^ 64 * r.2 → ∀ (𝒜 : Adversary slots Γ) q n, Counted 𝒜 q n →
  ∀ key target : ℝ, 0 ≤ key → 0 ≤ target → (∀ u, keyTerm (front (guess u 𝒜)) ≤ key) → (∀ u, targetTerm (front (guess u 𝒜)) ≤ target) →
    let figure : ℝ := frontTerm (hashes (q + 2 ^ 13 * n) n) n + 1 / 2 ^ 218 + 1.38 * (key ^ (0.9996 : ℝ) + target ^ (0.9996 : ℝ))
    (game Adaptive.Unopened).chance 𝒜 ≤ Γ.N * figure ∧ (2 ≤ Γ.T → (game Adaptive.Unapproved).chance 𝒜 ≤ Γ.N * figure)
/-- A call of the static game as a call of the adaptive one, and an adversary of the static game, which corrupts u before all else. -/
def lift : (c : Ora (.pairs slots) Γ ⊕ Move slots Γ) → Prog (Ora (.pairs slots) Γ ⊕ Act slots Γ) (Reply slots Γ) (Pairs.Reply slots Γ c)
  | .inl z => Common.call (R := Reply slots Γ) (.inl z)
  | .inr (.deal rest) => Option.map (· (hidden Γ)) <$> Common.call (R := Reply slots Γ) (.inr (.deal rest))
  | .inr m => Common.call (R := Reply slots Γ) (.inr (.move m))
def early (B : Pairs.Adversary slots Γ) : Adversary slots Γ := fun a => Common.call (R := Reply slots Γ) (.inr (.corrupt Γ.u)) >>= fun _ => (B a).via lift
/-- The adaptive game is no weaker than the static one. -/
def Covers : Prop := ∀ slots (Γ : Setting) (B : Pairs.Adversary slots Γ),
  (Pairs.game Unopened).chance B ≤ (game Adaptive.Unopened).chance (early B) ∧
  (Pairs.game Unapproved).chance B ≤ (game Adaptive.Unapproved).chance (early B)
end Pairs.Adaptive
end Ogive
