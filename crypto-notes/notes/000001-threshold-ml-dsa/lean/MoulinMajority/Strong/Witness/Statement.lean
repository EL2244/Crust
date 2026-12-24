import MoulinMajority.Strong.Statement
import MoulinMajority.Witness.Runs.Spec
/-! # A run reaches a release

The run is on a plain batch with no corrupt party, at the matrix 0 and a constant hash whose challenge is 0. So it shows that the count
is not always 0, and no more. It does not exercise corrupt parties, packed batches or a challenge of weight 49. The claim `Bounded` of the
statement limits the count from above. The runs of `Witness/Controls` show what it leaves out. -/
noncomputable section
namespace MoulinMajority.Strong
open Common Moulin.Proof
/-- Three parties make a key and a batch, and release an attempt on a message. The last argument of the count is not read here. -/
def Reaches : Prop := ∃ (G : Setup) (g : Oracles) (z : Witness.Play G) (key : KeyInfo) (m : Bytes), G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧
  (∀ ρ, g (.a ρ) = 0) ∧ (∀ y, sampleInBall (g (.h y)) = 0) ∧ Witness.Reached g z ∧ (∃ j, (j, key) ∈ z.2.1.reports) ∧
  releases false z.2.1 key.keyNo m [] ≠ 0
end MoulinMajority.Strong
