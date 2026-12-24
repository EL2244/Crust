import Nilas.ReadsOn.Statement
import Fips204.ReadsOn.Wide.Statement
/-! # Nilas with identity keys at ML-DSA-87

The step where identity keys at ML-DSA-87 call the same hash H and read on too (`Fips204/ReadsOn/Wide`). -/
noncomputable section
namespace Nilas.ReadsOn.Wide
open Common ShortLived Classical _root_.ReadsOn

/-- The step of `Nilas.ReadsOn.Step`, up to an answer that is short at ML-DSA-87. -/
def Step : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n q qS U m qI : ℕ) (𝒜 : Adversary P I),
  Bounded I qI → Counted P I 𝒜 q qS U m →
  Within (hash I.PK P.b).wide (game P I n 𝒜) (chance P I n 𝒜 + calls P n q qS m qI / 2 ^ 331)
/-- The same for each adversary with gains v, as in the first part of `Nilas.ReadsOn.Quantum`. -/
def Games : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) (n qS U m qI : ℕ) (𝒜 : Adversary P I) (v : Gains),
  Bounded I qI → Moves P I 𝒜 qS U m → v.Bounds Move.isOracle 𝒜 →
  WithinGames (parts P I n) (hash I.PK P.b).wide Move.isOracle 𝒜 (chance P I n 𝒜 + max 0 (v.search 1 (own P n qS m qI) (1 / 2 ^ 331)))
end Nilas.ReadsOn.Wide
