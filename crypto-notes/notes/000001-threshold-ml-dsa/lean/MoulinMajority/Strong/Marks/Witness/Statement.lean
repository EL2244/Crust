import MoulinMajority.Strong.Marks.Statement
import MoulinMajority.Strong.Witness.Controls
/-! # What the form by marks tells apart

The runs are those of `Strong/Witness/Controls`: three honest parties, a plain batch, the matrix 0 and a constant hash whose challenge is 0, so that
each valid signature has the same mark. They stop once the shares of b are sent, before any share of z. -/
noncomputable section
namespace MoulinMajority.Strong.Marks
open Common Moulin.Proof
/-- Two messages are signed and one attempt is released on the first. There one mark is excused and no other, and on the second message
none. One signature on the first message loses and two under its mark win, and one signature on the second wins. -/
def ExcusesOne : Prop := ∃ (G : Setup) (g : Oracles) (z : Witness.Play G) (n : ℕ) (j : Party G) (key : KeyInfo) (v : Vals) (m m' : Bytes)
  (d d' : Transcript G) (σ σ' : Sig), let s := z.2.1
  Plain3 G g ∧ Witness.Reached g z ∧ s.stored[n]? = some (j, key, v) ∧ InPhase s key.keyNo m d ∧ InPhase s key.keyNo m' d' ∧ σ'.ct = σ.ct ∧
  (∀ mu, ∀ l ∈ (fixed g (picks s mu)).support, ∀ ct, (Excused false s key.keyNo m mu l ct ↔ ct = σ.ct) ∧ ¬ Excused false s key.keyNo m' mu l ct) ∧
  fixed g (wins false (n, m, [σ]) s) = .pure false ∧ fixed g (wins false (n, m, [σ, σ']) s) = .pure true ∧
  fixed g (wins false (n, m', [σ]) s) = .pure true
/-- An honest party has sent its share of b in a signed phase. No mark is excused, and one signature wins. In the run the test rejects,
which the claim does not state. -/
def ExcusesNone : Prop := ∃ (G : Setup) (g : Oracles) (z : Witness.Play G) (n : ℕ) (j : Party G) (key : KeyInfo) (v : Vals) (m : Bytes)
  (d : Transcript G) (σ : Sig), let s := z.2.1
  Plain3 G g ∧ Witness.Reached g z ∧ s.stored[n]? = some (j, key, v) ∧ InPhase s key.keyNo m d ∧ SentBit s d ∧
  (∀ mu, ∀ l ∈ (fixed g (picks s mu)).support, ∀ ct, ¬ Excused false s key.keyNo m mu l ct) ∧ fixed g (wins false (n, m, [σ]) s) = .pure true
end MoulinMajority.Strong.Marks
