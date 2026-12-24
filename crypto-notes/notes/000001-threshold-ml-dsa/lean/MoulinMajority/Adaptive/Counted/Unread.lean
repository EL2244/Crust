import MoulinMajority.Adaptive.Counted.Front
/-! # What the messages and outputs of an honest party do not depend on

Tidy moves write vectors of at most 2^22 values for at most 256 parties, and the front cuts the streams and private parts of parties
outside a session. The claim runs one way. If a party goes on under some replies, it goes on under the trimmed replies, and it sends
the same messages and keeps the same outputs. The converse fails (read from the steps by hand), since the test of degree compares
whole entries, and an entry with a tail off the polynomial makes a party abort.

Trimming leaves the audited candidates, the request, the nonces and aux as they are, and a trimmed reply need not be the reading of a
tidy one. The bound of 32 attempts is a premise of the two steps that read attempts. The game's own tests lie outside the claim. They
compare transcripts and tags, a party's own entry, and the nonces of all parties. -/
noncomputable section
namespace MoulinMajority.Adaptive.Counted.Front
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {O Q β : Type} {R : Q → Type}

/-- The first 2^22 values. -/
def head (x : Vals) : Vals := MoulinMajority.cut (2 ^ 22, 2 ^ 22) x
/-- The first values for the parties of the session. -/
def heads (t : Task G) (l : Party G → Vals) : Party G → Vals := only (participants t) 0 fun j => head (l j)
/-- The reply with its vectors trimmed, and with the first 2^17 bits of the first 40 rows. -/
def trimmed (t : Task G) (r : Broadcast G) : Broadcast G :=
  { r with sum := head r.sum, word := head r.word, list := heads t r.list, rows := fun g n => g < 40 ∧ n < 2 ^ 17 ∧ r.rows g n }
/-- What a party holds, less the streams and private parts of parties outside the session, the tails of private parts, and dithers past 64. -/
def held (t : Task G) (o : PartyState G) : PartyState G :=
  ⟨only (participants t) 0 o.streams, fun b => heads t (o.received b), fun c => if c < 64 then o.dither c else 0⟩
/-- As long as p goes on, p' does the same on trimmed replies, where f trims what the party holds and same compares results. -/
def Alike (t : Task G) (f : O → O) (same : β → β → Prop) : PartySteps G O Q R β → PartySteps G O Q R β → Prop
  | .fail, _ => True | .done b, .done b' => same b b'
  | .send m k, .send m' k' => (m' = { m with body := m'.body } ∧ ∀ o, m'.body (f o) = m.body o) ∧
      ∀ r l, Alike t f same (k r l) (k' (trimmed t r) (heads t l))
  | .ask x k, p' => ∃ k', p' = .ask x k' ∧ ∀ y, Alike t f same (k y) (k' y)
  | _, _ => False
/-- The steps before and after the commit point go on alike under trimmed replies. -/
def Unread : Prop := ∀ (G : Setup) (t : Task G) (i : Party G), G.Fit → t.Ok → let both {γ : Type} (p p' : PostCommit G γ) := Alike t id Eq p p'
  (Alike t (held t) (fun κ κ' : PrepResult G => κ'.revealed = κ.revealed ∧ ∀ j o, κ'.out j (held t o) = κ.out j o)
    (t.plan.party t i) (t.plan.party t i)) ∧
  (∀ sid no of, both (keygenFinish t i sid no of) (keygenFinish t i sid no of)) ∧
  (∀ key word told, (∀ τ, 32 ≤ τ → told τ = none) → both (openMaskedKey t i key word told) (openMaskedKey t i key (head word) told)) ∧
  (∀ p ts m, ts.length ≤ 32 → both (signing t i p ts m) (signing t i p ts m)) ∧
  ∀ key ρ no, t.receivers = G.members ρ → both (resharing t i key ρ no) (resharing t i key ρ no)
end MoulinMajority.Adaptive.Counted.Front
