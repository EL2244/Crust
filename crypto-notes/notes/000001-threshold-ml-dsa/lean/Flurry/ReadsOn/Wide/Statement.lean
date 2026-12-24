import Flurry.ReadsOn.Statement
import Fips204.ReadsOn.Wide.Statement
/-! # Flurry with identity keys at ML-DSA-87

The step where identity keys at ML-DSA-87 call the same hash H and read on too (`Fips204/ReadsOn/Wide`). -/
noncomputable section
namespace Flurry.ReadsOn.Wide
open Common Classical Setup Strong _root_.ReadsOn

/-- The step of `Flurry.ReadsOn.Step`, up to an answer that is short at ML-DSA-87. -/
def Step : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) (qI w q qS qD v : ℕ)
  (𝒜 : Adversary G I K w), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD v → (∀ i, Law.Calls Move.isHash (𝒜 i) q) →
  Within alone.wide (game S 𝒜) (chance S 𝒜 + calls G qI w q qS / 2 ^ 331)
/-- The same for each adversary with gains v, as in the first part of `Flurry.ReadsOn.Quantum`. -/
def Games : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) (qI w qS qD u : ℕ)
  (𝒜 : Adversary G I K w) (v : Gains), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD u → v.Bounds Move.isHash 𝒜 →
  WithinGames (parts S w) hash.wide Move.isHash 𝒜 (chance S 𝒜 + max 0 (v.search 1 (calls G qI w 0 qS) (1 / 2 ^ 331)))
end Flurry.ReadsOn.Wide
