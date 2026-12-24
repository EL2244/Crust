import Freshet.ReadsOn.Statement
import Fips204.ReadsOn.Wide.Statement
/-! # Freshet with identity keys at ML-DSA-87

The step where identity keys at ML-DSA-87 call the same hash H and read on too (`Fips204/ReadsOn/Wide`). -/
noncomputable section
namespace Freshet.ReadsOn.Wide
open Common ShortLived Dealing _root_.ReadsOn

/-- The step of `Freshet.ReadsOn.Step`, up to an answer that is short at ML-DSA-87. -/
def Step : Prop := ∀ (G : Setting) (w : ℕ), G.SchemeCalls w → Verifies G w → ∀ (𝒜 : Showing.Adversary G) (qh qm : ℕ),
  (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) → ∀ E : Ending G → Prop,
  Within (hash G).wide (E <$> Unnumbered.game 𝒜) (Unnumbered.chance 𝒜 E + (qh + (G.N + qm + G.D) * w + 4 * qm + 4 : ℕ) / 2 ^ 331)
end Freshet.ReadsOn.Wide
