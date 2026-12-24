import Refine.MoulinUnaided.Statement.Reading
/-! # An honest reply passes -/
namespace Refine.MoulinUnaided.Wire
open Common
/-- All places share the parties, the digest and their pair keys, the fields are of sane size, the products are handed out
in their numbers, and each sender has sent its message in its form. Then a signer takes the coordinator's reply, and reads
the common part that the coordinator holds. -/
def Honest : Prop := ∀ O (ch : ℕ → Chan) (data : ℕ → List Bytes) (g : Gather) handed dg j,
  (∀ i, (ch i).parties = g.parties ∧ (ch i).place = i ∧ (ch i).party ∧ (ch i).dg = dg ∧ ∀ k, (ch i).key k = (ch k).key i) →
  g.parties.Fine → (∀ f ∈ g.fields, f.Fine g.parties) → Hands g handed → g.owing = [] →
  (∀ i y, g.came i = some y → y = (ch i).message O ⟨g.fields, data i⟩ ∧ Fits (g.fields.flatMap (·.sent g.parties i)) y ∧
    List.Forall₂ (Sized (ch i)) g.fields (data i)) → j ∈ g.parties.places .signers →
  ∃ l, (ch j).receive O ⟨g.fields, data j⟩ (g.reply handed O j) = .ok (l, (ch j).absorb O l) ∧ l.common = (g.landed handed).common
end Refine.MoulinUnaided.Wire
