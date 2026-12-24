import Consensus.Statement.Start
import Consensus.Statement.Standard
import Consensus.Statement.Cost
/-! # Posts, approvals and other items

Blocks carry items that the vote keys of members sign, such as the post of a next key (kind 5) and the approval of a
change (kind 6). This game adds one call to the game of lists: an honest party checks a member's signature on an item,
and hashes any data beside it, such as a body or a change. The same forgers and a finder that also reads these data
bound the chance of a fork and the chance that a false item passes. An honest key signs any item on request, so a true
item shows only that the key was asked. The checks that an honest member makes before it approves, signatures under keys
that no member lists yet, the tie of data to blocks and the next committee are not in this game. -/
noncomputable section
namespace Consensus.Items
open Common Classical Finset

/-- The check of member j's signature on an item of some kind, under the domain of a term, with labelled data that the
party hashes. -/
structure Check where
  (term : Term) (member : ℕ) (kind : Fin 256) (rest sig : Bytes) (data : List (Bytes × Bytes))
abbrev Move := Call ⊕ Check
abbrev Moves := List (Move × Option Bytes)
/-- The calls of the game of lists among the moves. -/
def view (log : Moves) : Log := log.filterMap fun | (.inl c, r) => some (c, r) | (.inr _, _) => none

variable (G : Setting) (n : ℕ) (log : Moves)
/-- The signed message of an item. -/
def Check.message (c : Check) : Bytes := 0 :: 0 :: plain (c.term.domain (S G)) c.member (c.kind :: c.rest)
def Check.key (c : Check) : Bytes := (c.term.seats[c.member]?.map (·.key)).getD []
/-- A check passes if the term fits, the kind is above those of votes, and the signature verifies under the member's key. -/
def Allowed : Move → Prop
  | .inl c => Consensus.Allowed G (view log) c
  | .inr c => c.term.Fits (S G) ∧ 3 < c.kind ∧ c.member < c.term.size ∧ G.verify c.key (c.message G) c.sig
def answer (m : Move) (log : Moves) : Keyed (Option Bytes × Moves) :=
  if Allowed G log m then
    match m with
    | .inl c => do
      (c.shows G).forM fun k => (fun _ => ()) <$> call k
      let r ← c.act G
      pure (r, (m, r) :: log)
    | .inr c => do
      let _ ← call (.shown c.key (c.message G) c.sig)
      pure (none, (m, none) :: log)
  else pure (none, log)
abbrev Adversary := Prog Move (fun _ => Option Bytes) Unit
def run (A : Adversary) : Keyed Moves := Prod.snd <$> A.serve (answer G) []
def play (A : Adversary) : Closed Moves := Prod.fst <$> (run G A).serve (store (S G) n) ([], [])
/-- All inputs that honest parties hash, the data of checks among them. -/
def inputs (log : Moves) : List (Bytes × Bytes) := log.flatMap fun
  | (.inl c, _) => c.inputs | (.inr c, _) => hd c.term.turn :: cd c.term.seats :: c.data
def finder (A : Adversary) : Closed ((Bytes × Bytes) × (Bytes × Bytes)) := do
  let xs := inputs (← play G n A)
  pure (((xs ×ˢ xs).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2).getD (([], []), ([], [])))

/-- An item passed under a member's honest key, which at that time had not leaked and had not signed it. A key has signed once its signer ran on the message, also if the signer gave up. -/
def FalseItem : Prop := ∃ c r early i, (.inr c, r) :: early <:+ log ∧ Holds (view log) c.term c.member i ∧
  ¬ Did (view early) (.corrupt i) ∧ ¬ Did (view early) (.other i (c.message G))
/-- Two hashed inputs, such as two bodies or two changes, have one digest. -/
def Collides : Prop := ∃ x ∈ inputs log, ∃ y ∈ inputs log, x ≠ y ∧ G.hash x.1 x.2 = G.hash y.1 y.2

/-- **Safety with items.** A fork among trusted headers, a fork or an uncovered header above any start, evidence against an innocent member, a false
item or a collision on any hashed data needs a forgery under one of the n honest keys or a collision that the finder
shows. No term is added to the bound. -/
def Safety : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => Forked G (view log) ∨ (∃ z x y, From (view log) z x ∧ From (view log) z y ∧ ¬ Above G (view log) x y ∧
        ¬ Above G (view log) y x) ∨
      (∃ z h, From (view log) z h ∧ ¬ FinalFrom G (view log) z h) ∨ Framed (view log) ∨ FalseItem G log ∨
      Collides G log) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)

/-- The forger asks its signer no more often than the adversary asks the honest keys for signatures. -/
def FewQueries : Prop := ∀ (G : Setting) (n i m : ℕ) (A : Adversary) (pk : Bytes),
  A.Calls (Sum.elim Call.signs fun _ => false) m → (forger (S G) n i (run G A) pk).Calls Sum.isRight m

/-- A duty of honest keys on posts: the body of a post begins with a key that an honest validator has drawn. The game has
no holders of keys, so the duty does not say who drew the key, or that it has not leaked. -/
def PostsDrawn (log : Log) : Prop := ∀ i domain j rest r early,
  (.other i (0 :: 0 :: plain domain j (5 :: rest)), r) :: early <:+ log → rest.take G.keyLen ∈ keys early
/-- **Posted keys.** Under this duty, a post that passes for a member whose honest key had not leaked names a key that an honest
validator drew, unless an item was false. -/
def PostedKeys : Prop := ∀ (G : Setting) (log : Moves), PostsDrawn G (view log) → ¬ FalseItem G log →
  ∀ c r early i, (.inr c, r) :: early <:+ log → c.kind = 5 → Holds (view log) c.term c.member i →
    ¬ Did (view early) (.corrupt i) → c.rest.take G.keyLen ∈ keys (view early)
/-- **Approvals.** If one item passes for each member of a set A of a term with few faulty members, then all
of them but f list an honest key that has not leaked and was asked to sign it, unless an item was false. Members are
counted, and several may list one key. -/
def Approvals : Prop := ∀ (G : Setting) (log : Moves) (T : Term) (kind : Fin 256) (rest : Bytes) (A : Finset ℕ),
  ¬ FalseItem G log → Few (view log) T → (∀ j ∈ A, j < T.size) →
  (∀ j ∈ A, ∃ sig data r, (.inr ⟨T, j, kind, rest, sig, data⟩, r) ∈ log) →
  A.card - faults T.size ≤ #{j ∈ A | ∃ i, Holds (view log) T j i ∧ ¬ Did (view log) (.corrupt i) ∧
    Did (view log) (.other i (0 :: 0 :: plain (T.domain (S G)) j (kind :: rest)))}

end Consensus.Items
