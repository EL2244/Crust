import MoulinHelped.Adaptive.Counted.Front
/-! # What the messages and outputs of an honest party do not depend on

Tidy moves write vectors of at most 2^22 values for at most 256 parties, and the front cuts the streams and private parts of parties
outside a session. The claim runs one way. If a party goes on under some replies, it goes on under the trimmed replies, and it sends
the same messages and keeps the same outputs. The converse is not claimed. It fails by reading, since the test of degree compares whole
entries, and an entry with a tail off the polynomial makes a party abort.

Trimming leaves the audited candidates, the request, the nonces and aux as they are, and a trimmed reply need not be the reading of a
tidy one. The bound of 32 attempts is a premise of the steps that read attempts. The game's own tests lie outside the claim. They compare
transcripts and tags, a party's own entry, and the nonces of all parties. The pads of a round of four lie outside it too, the one from the
streams (PadReads in Adaptive/Counted/Front) and the one that the adversary names.

Steps of the tag test are compared only after the cut of the front. A second claim names the map and the sums of such a step. -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Front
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
/-- The messages differ in their bodies alone, and in what the front cuts from a round of the tag test. -/
def Akin (m m' : Outgoing G O) : Prop := m' = { m with body := m'.body, step := m'.step } ∧ cutStep m'.step = cutStep m.step
/-- As long as p goes on, p' does the same on trimmed replies, where f trims what the party holds and same compares results. -/
def Alike (t : Task G) (f : O → O) (same : β → β → Prop) : PartySteps G O Q R β → PartySteps G O Q R β → Prop
  | .fail, _ => True | .done b, .done b' => same b b'
  | .send m k, .send m' k' => (Akin m m' ∧ ∀ o, m'.body (f o) = m.body o) ∧
      ∀ r l, Alike t f same (k r l) (k' (trimmed t r) (heads t l))
  | .ask x k, p' => ∃ k', p' = .ask x k' ∧ ∀ y, Alike t f same (k y) (k' y)
  | _, _ => False
/-- The steps before and after the commit point read trimmed replies alike. -/
def Unread : Prop := ∀ (G : Setup) (t : Task G) (i : Party G), G.Fit → t.Ok → let both {γ : Type} (p p' : PostCommit G γ) := Alike t id Eq p p'
  (Alike t (held t) (fun κ κ' : PrepResult G => κ'.revealed = κ.revealed ∧ ∀ j o, κ'.out j (held t o) = κ.out j o)
    (t.plan.party t i) (t.plan.party t i)) ∧
  (∀ sid no of, both (keygenFinish t i sid no of) (keygenFinish t i sid no of)) ∧
  (∀ key word told, (∀ τ, 32 ≤ τ → told τ = none) → both (openMaskedKey t i key word told) (openMaskedKey t i key (head word) told)) ∧
  (∀ p ts m, ts.length ≤ 32 → both (signing t i p ts m) (signing t i p ts m) ∧ both (fastSigning t i p ts m) (fastSigning t i p ts m)) ∧
  ∀ key ρ no, both (resharing t i key ρ no) (resharing t i key ρ no)
/-- Each step of the tag test among the steps p carries the map x.1 to the tagged share and the sums x.2. -/
def Carries (x : (OutputShares → Vals) × Vals) : PostCommit G β → Prop
  | .send m k => (∀ n of y s, m.step = .tag n of y s → (y, s) = x) ∧ ∀ r l, Carries x (k r l)
  | .ask _ k => ∀ y, Carries x (k y) | _ => True
/-- The kind of task and the sum of the first reply after the commit point fix the map and the sums of each step of the tag test. The steps of
a batch carry each map, so they hold no tag test. -/
def TagMap : Prop := ∀ (G : Setup) (t : Task G) (i : Party G),
  let fixes (f : Vals → OutputShares → Vals) (n : ℕ × ℕ) (p : PostCommit G Unit) :=
    ∃ m k, p = .send m k ∧ m.step = .other ∧ ∀ r l, Carries (f r.sum, skip n r.sum) (k r l)
  (∀ sid no of, fixes keyTagged (4253, 2597) (keygenFinish t i sid no of)) ∧
  (∀ key ρ no, fixes (fun v o => MoulinMajority.cut (5912, 2608) (o .keyMask + v)) (5912, 2608) (resharing t i key ρ no)) ∧
  ∀ x, (∀ key word told, Carries x (openMaskedKey t i key word told)) ∧ ∀ p ts m, Carries x (signing t i p ts m) ∧ Carries x (fastSigning t i p ts m)
end MoulinHelped.Adaptive.Counted.Front
