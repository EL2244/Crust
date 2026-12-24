import Consensus.Statement.Game
/-! # A client that reads a proof in place of a list

An aggregate proof claims that some members of a term have signed one statement, and shows no signature. This game adds
one call to the game of lists: a party accepts a header on such a claim. The claim passes on its shape alone. Whatever
tests a proof holds no vote key, so it is a layer in front of the honest parties and part of the adversary. A claim is
*false* if it names a member whose honest key had not leaked and had not signed. The bound on safety gains the chance
of a false claim, which unforgeability of the aggregate bounds. -/
noncomputable section
namespace Consensus.Claimed
open Common Classical Finset

/-- The members of a term that have, by the claim, finalized a header in an epoch and a view on a parent view, or
attested it. -/
structure Claim where
  (term : Term) (header : Header) (views : Option (U64 × U64 × U64)) (members : List ℕ)
/-- A claim reads as a list with no signatures. -/
def Claim.reason (c : Claim) : Reason :=
  match c.views with
  | some (e, v, u) => .finalized e v u (c.members.map (·, []))
  | none => .attested (c.members.map (·, []))
/-- The calls of the game of lists, and the acceptance of a header on a claim. -/
abbrev Move := Call ⊕ Claim
abbrev Moves := List (Move × Option Bytes)
def Move.read : Move → Call
  | .inl c => c
  | .inr c => .accept c.term c.header c.reason
/-- The log as the rules and the claims of the game of lists read it. So a header accepted on a claim counts as accepted,
and claimed attestations of a quorum count in `Trusted` and `Strict` as attestation lists do. -/
def view (log : Moves) : Log := log.map fun x => (x.1.read, x.2)

variable (G : Setting) (n : ℕ) (log : Moves)
/-- A claim passes the tests of an acceptance, with ascending members of the term in place of signatures. -/
def Allowed : Move → Prop
  | .inl c => Consensus.Allowed G (view log) c
  | .inr c => c.term.Fits (S G) ∧ (Did (view log) (.launch c.term.turn) ∨ ∃ T, Accepted (view log) T c.term.turn) ∧
      c.members.Pairwise (· < ·) ∧ (∀ j ∈ c.members, j < c.term.size) ∧
      c.reason.Enough G (view log) c.term c.header
def answer (m : Move) (log : Moves) : Keyed (Option Bytes × Moves) :=
  if Allowed G log m then
    match m with
    | .inl c => do
      (c.shows G).forM fun k => (fun _ => ()) <$> call k
      let r ← c.act G
      pure (r, (m, r) :: log)
    | .inr _ => pure (none, (m, none) :: log)
  else pure (none, log)
abbrev Adversary := Prog Move (fun _ => Option Bytes) Unit
def run (A : Adversary) : Keyed Moves := Prod.snd <$> A.serve (answer G) []
def play (A : Adversary) : Closed Moves := Prod.fst <$> (run G A).serve (store (S G) n) ([], [])
/-- The finder of collisions, as in the game of lists. -/
def finder (A : Adversary) : Closed ((Bytes × Bytes) × (Bytes × Bytes)) := do
  let xs := (view (← play G n A)).flatMap (·.1.inputs)
  pure (((xs ×ˢ xs).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2).getD (([], []), ([], [])))

/-- The statement that the members of a claim are held to have signed. -/
def Claim.subject (c : Claim) : Subject :=
  match c.views with
  | some (e, v, u) => .finalize ⟨e, v, u, (digest (S G) c.header).1⟩
  | none => .attest c.header.height (digest (S G) c.header).1
/-- A claim passed that names a member with an honest key, which at that time had not leaked and had not signed the
member's message. -/
def Broken : Prop := ∃ c r early, (.inr c, r) :: early <:+ log ∧ ∃ j ∈ c.members, ∃ i, Holds (view log) c.term j i ∧
  ¬ Did (view early) (.corrupt i) ∧
  ∀ T k s g, Did (view early) (.vote i T k s g) → message (S G) T k s ≠ message (S G) c.term j (c.subject G)

/-- **Safety with claims.** A fork among trusted headers, or evidence against an innocent member, needs a forgery under
one of the n honest keys, a collision of the hash or a false claim. -/
def Safety : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => Forked G (view log) ∨ Framed (view log)) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A) + chance (Broken G <$> play G n A)
/-- If each term in which a header was accepted has few faulty members, every accepted header is trusted, on a claim as
on a list. -/
def AllTrusted : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), ∀ log ∈ (Env.closed.law (play G n A)).support,
  (∀ T h, Accepted (view log) T h → Few (view log) T) → ∀ T h, Accepted (view log) T h → Trusted (view log) h

end Consensus.Claimed
