import RangeKeys.ReadsOn.Statement
import Fips204.ReadsOn.Wide.Statement
/-! # Range keys with identity keys at ML-DSA-87

The step where identity keys at ML-DSA-87 call the same hash H and read on too (`Fips204/ReadsOn/Wide`). -/
noncomputable section
namespace RangeKeys.ReadsOn.Wide
open Common Classical Finset Hashed Hashed.Plain _root_.ReadsOn

/-- The step of `RangeKeys.ReadsOn.Step`, up to an answer that is short at ML-DSA-87. -/
def Step : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (w : ℕ), Sized G w →
  ∀ (𝒜 : Hashed.Adversary B X) (k n m : ℕ), Hashed.Asks 𝒜 n m → (∀ i, Law.Calls Hashed.Move.isHash (𝒜 i) k) →
  Within (hash B X).wide (Hashed.game 𝒜) (Hashed.chance 𝒜 + (k + (B.n + n + G.D) * w + 2 * n + 4 * m : ℕ) / 2 ^ 331)
/-- The same for each adversary with gains v, as in the first part of `RangeKeys.ReadsOn.Quantum`. -/
def Games : Prop := ∀ (G : Setting) (B : Book G) (X : Full.Dealing G) (w : ℕ), Sized G w → ∀ (𝒜 : Hashed.Adversary B X) (v : Gains) (n m : ℕ),
  Hashed.Asks 𝒜 n m → v.Bounds Hashed.Move.isHash 𝒜 → WithinGames (parts B X) (hash B X).wide Hashed.Move.isHash 𝒜
    (Hashed.chance 𝒜 + max 0 (v.search 1 ((B.n + n + G.D) * w + 2 * n + 4 * m) (1 / 2 ^ 331)))
end RangeKeys.ReadsOn.Wide
