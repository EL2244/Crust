import MoulinHelped.Strong.Statement
import MoulinHelped.Witness.Runs.Spec
/-! # What the count tells apart in four rounds

The runs have two signers, one helper and no corrupt party, at the matrix 0 and with each challenge 0, which FIPS 204 never gives. In the
proof the hash is constant, and MAC keys, nonce and third reply are 0, so z has no cover: the runs show that the count reads v and b, and
no more. They do not exercise corrupt parties, packed batches or a challenge of weight 49. -/
noncomputable section
namespace MoulinHelped.Strong
open Common Moulin.Proof
/-- Three parties make a key and a batch on it, with two signers and one helper. Each signer sends all its messages of a phase in four rounds
on attempt 0. The points o are those of the batch that the signers' runs of this phase hold. The returned test value is the true one if fair
is set, the test accepts it if passes is set, it accepts the true value if sound is set, and the count on the message is n. True and
accepted are read on the points of the two least parties, and the claim does not say that the points fit or that the batch's check was right. -/
def Ends (fair passes sound : Bool) (n : ℕ∞) : Prop := ∃ (G : Setup) (g : Oracles) (z : Witness.Play G) (key : KeyInfo), G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧
  (∀ ρ, g (.a ρ) = 0) ∧ (∀ y, sampleInBall (g (.h y)) = 0) ∧ Witness.Reached g z ∧ (∃ j, (j, key) ∈ z.2.1.reports) ∧
  ∃ y ∈ z.2.1.sessions, let t := y.2.1.task
    y.1 = key.keyNo ∧ (∃ K, t = .batch Finset.univ key K) ∧ t.signers.card = 2 ∧ (y.2.1.past.headD {}).fast ∧
    (y.2.1.past.headD {}).request.1 = [0] ∧ z.2.1.Signed y.2.1 ∧
    (∃ r₁ r₂ r₃, (∀ j ∈ t.signers \ G.corrupt, (j, ⟨t, r₃ :: r₂ :: r₁ :: y.2.1.past⟩) ∈ z.2.1.fast.marks.map (·.1)) ∧
      ∃ (no : ℕ) (o : Party G → OutputShares), (∀ j ∈ t.parties \ G.corrupt, ∃ b ∈ z.2.1.runs, b.party = j ∧ b.own = (no, o j)) ∧
        (∀ j ∈ t.signers, ∃ b ∈ z.2.1.runs, b.party = j ∧ b.transcript = ⟨t, r₃ :: r₂ :: r₁ :: y.2.1.past⟩ ∧ b.own = (no, o j)) ∧
        ((r₂.sum 0).1 = trueValue t 0 0 (secretOf t.parties t.f o) ↔ fair) ∧
        (Accepted t.row (secretOf t.parties t.f o) 0 (r₂.sum 0).1 ↔ passes) ∧
        (Accepted t.row (secretOf t.parties t.f o) 0 (trueValue t 0 0 (secretOf t.parties t.f o)) ↔ sound)) ∧
    releases false z.2.1 y.1 y.2.2.1 [] = n
/-- An accepted attempt counts once. A false test value that the test accepts counts 0, whether the test accepts the true value or not,
and so does a true one that it rejects. -/
def Tells : Prop := Ends true true true 1 ∧ Ends false true true 0 ∧ Ends false true false 0 ∧ Ends true false false 0
end MoulinHelped.Strong
