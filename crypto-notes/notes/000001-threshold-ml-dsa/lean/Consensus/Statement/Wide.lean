import Consensus.Statement.Game
import Consensus.Statement.Start
import Consensus.Statement.Cost
/-! # Lists of votes under all of Simplex's settings

The first game (`Consensus.Statement.Game`) gives each leader one view and tests each block in full before the notarize
vote. Commonware's Simplex can also keep a leader for a span of several views, vote on a child before its parent is
certified, let the next leader vote early on its own proposal, and test a block only before the finalize vote. This game
adds these settings, with a call by which a validator certifies a notarized proposal and signs nothing. Headers, lists,
premises and claims are those of the first game, read on the log of its calls. The rules that read a validator's own
earlier votes hold while its journal is whole, so a validator that loses its journal is played as a corrupt one. Only
Safety, with finality and from a checkpoint, AllTrusted and the count of queries are restated here: the side signer, the group key, claims on proofs and lasting
safety are proved on the first game alone. Honest parties decide the rules by a search of the log; Boolean forms are in
`Consensus.Witness.Wide.Variant`. -/
noncomputable section
namespace Consensus
namespace Wide
open Common Classical Finset

/-- The settings, which may change with the term and the epoch. Views come in spans of `span` views under one leader
(Commonware's term length), and a span of 0 makes the whole epoch one span. `leader` names the member that is known ahead to lead the span that starts at a view; an
elector that reads certificates names no member here. Under `deferred` tests a block embeds its context: epoch, view,
parent view and the parent's digest, held here in the four fields of a proposal. `embed` gives the label and the data,
made of the context and the rest of the block, whose hash is the body of the header. -/
structure Mode where
  (span : Term → (epoch : U64) → ℕ) (leader : Term → (epoch view : U64) → ℕ) (deferred : Term → (epoch : U64) → Bool)
  (embed : Proposal → Bytes → Bytes × Bytes)
/-- The data of a body fix its context. -/
def Mode.Fits (M : Mode) : Prop := ∀ c c' rest rest', M.embed c rest = M.embed c' rest' → c = c'
/-- The first view of the span that holds view v. Views count from 1. -/
def Mode.start (M : Mode) (T : Term) (e : U64) (v : ℕ) : ℕ := (v - 1) / M.span T e * M.span T e + 1

inductive WCall
  /-- A call of the first game. -/
  | base (c : Call)
  /-- The validator with key i, member j of the term, certifies the proposal p. -/
  | certify (i : ℕ) (T : Term) (j : ℕ) (p : Proposal) (g : Grounds)
  /-- A party reads the block of the header x, and finds the context c in it. -/
  | read (x : Header) (c : Proposal) (rest : Bytes)
abbrev WLog := List (WCall × Option Bytes)
/-- The calls of the first game, in order. -/
def WLog.calls (L : WLog) : Log := L.filterMap fun
  | (.base c, r) => some (c, r)
  | _ => none

variable (M : Mode) (G : Setting) (L : WLog) (T : Term) (i j : ℕ) (g : Grounds)
def Certified (p : Proposal) : Prop := ∃ g r, (WCall.certify i T j p g, r) ∈ L
def Embeds (x : Header) (c : Proposal) : Prop := ∃ rest r, (WCall.read x c rest, r) ∈ L
/-- Key i has cast the vote s as member j. -/
def Cast (s : Subject) : Prop := ∃ g, Did L.calls (.vote i T j s g)
def Seen (s : Subject) : Prop := s ∈ g.lists.map (·.1)
/-- The validator has certified p or has seen it finalized. -/
def Firm (p : Proposal) : Prop := Certified L T i j p ∨ Seen g (.finalize p)
/-- The validator has voted for p or has seen it notarized. -/
def Hoped (p : Proposal) : Prop := Cast L T i j (.notarize p) ∨ Seen g (.notarize p)
/-- The rule for each subject.
A validator notarizes a block of the epoch if each view since the parent view is covered by a nullification at or below
it in its span, no view is skipped inside a span, and the parent is the origin or firm. A parent in the view just before
may be hoped for alone, inside a span or for the leader's own early vote. The block passes its test, which under
deferred tests is only its context, or repeats the last block of the epoch.
It nullifies no view below one that it finalized in the same span. It finalizes what it has certified, and after a
nullify vote it finalizes a later view of the span only once it has seen a finalization between the two. A nullify vote
and a finalize vote in one view are left to `Twice`, which counts such a key as faulty. -/
def Rule : Subject → Prop
  | .notarize p =>
    let y := (digest (S G) g.parent).1
    p.payload = (digest (S G) g.block).1 ∧ epochOf G.length g.block.height = p.epoch ∧ p.parent < p.view ∧
    (∀ w : U64, p.parent < w → w < p.view →
      ∃ w' : U64, M.start T p.epoch w ≤ w' ∧ w' ≤ w ∧ Seen g (.nullify p.epoch w')) ∧
    (M.start T p.epoch p.view ≠ p.view → (p.parent : ℕ) + 1 = p.view) ∧
    (if p.parent = 0 then Origin G L.calls T p.epoch g.parent else ∃ u,
      let r := ⟨p.epoch, p.parent, u, y⟩
      Firm L T i j g r ∨ Hoped L T i j g r ∧ (p.parent : ℕ) + 1 = p.view ∧
        (M.start T p.epoch p.view ≠ p.view ∨ M.leader T p.epoch p.view = j)) ∧
    ((if M.deferred T p.epoch then Embeds L g.block ⟨p.epoch, p.view, p.parent, y⟩ else Link G g.parent g.block) ∨
      g.block = g.parent ∧ IsLast G.length g.block.height)
  | .nullify e w => ∀ p, Cast L T i j (.finalize p) → p.epoch = e → M.start T p.epoch p.view ≤ w → p.view ≤ w
  | .finalize p => Certified L T i j p ∧
    ∀ w : U64, M.start T p.epoch p.view ≤ w → w < p.view → Cast L T i j (.nullify p.epoch w) →
      ∃ r, Seen g (.finalize r) ∧ r.epoch = p.epoch ∧ w ≤ r.view ∧ r.view < p.view
  | .attest k d => Consensus.Rule G L.calls T g (.attest k d)
/-- The rule of certification. The proposal is notarized. Inside a span, and for a leader that has voted at the start
of its span on the view just before, a proposal of that view is firm. Under deferred tests the block now passes its full
test on the parent that its context names, or the validator takes it for a repeat of the last block: its context names
an earlier view, or an earlier proposal with this block is known. -/
def CertRule (p : Proposal) : Prop :=
  Seen g (.notarize p) ∧
  (M.start T p.epoch p.view ≠ p.view ∨ M.leader T p.epoch p.view = j ∧ (p.parent : ℕ) + 1 = p.view ∧
      (∃ r, Cast L T i j (.notarize r) ∧ r.epoch = p.epoch ∧ r.view = p.view) →
    p.parent = 0 ∨ ∃ r, Firm L T i j g r ∧ r.epoch = p.epoch ∧ (r.view : ℕ) + 1 = p.view) ∧
  (M.deferred T p.epoch → p.payload = (digest (S G) g.block).1 ∧
    ((∃ c, Embeds L g.block c ∧ c.payload = (digest (S G) g.parent).1 ∧ Link G g.parent g.block) ∨
      IsLast G.length g.block.height ∧ ((∃ c, Embeds L g.block c ∧ c.view < p.view) ∨
        ∃ r, (Firm L T i j g r ∨ Hoped L T i j g r) ∧ r.epoch = p.epoch ∧ r.view < p.view ∧ r.payload = p.payload)))
def Allowed : WCall → Prop
  | .base (.vote i T j s g) => Live L.calls i ∧ T.Fits (S G) ∧ Holds L.calls T j i ∧
      (∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length) ∧ Rule M G L T i j g s
  | .base c => Consensus.Allowed G L.calls c
  | .certify i T j p g => T.Fits (S G) ∧ Holds L.calls T j i ∧
      (∀ l ∈ g.lists, Passes (S G) T l.1 l.2 ∧ quorum T.size ≤ l.2.length) ∧ CertRule M G L T i j g p
  | .read x c rest => x.body = G.hash (M.embed c rest).1 (M.embed c rest).2

/-! ## The game -/

/-- A certification shows the signatures in its lists, as a vote does. -/
def WCall.shows : WCall → List KeyCall
  | .base c => c.shows G
  | .certify i T j p g => (Call.vote i T j (.finalize p) g).shows G
  | .read .. => []
def WCall.act : WCall → Keyed (Option Bytes)
  | .base c => c.act G
  | _ => pure none
def WCall.inputs : WCall → List (Bytes × Bytes)
  | .base c => c.inputs
  | .certify _ T _ _ g => [hd T.turn, cd T.seats, hd g.block, hd g.parent]
  | .read _ c rest => [M.embed c rest]
def answer (c : WCall) (log : WLog) : Keyed (Option Bytes × WLog) :=
  if Allowed M G log c then do
    (c.shows G).forM fun k => (fun _ => ()) <$> call k
    let r ← c.act G
    pure (r, (c, r) :: log)
  else pure (none, log)
abbrev Adversary := Prog WCall (fun _ => Option Bytes) Unit
def run (A : Adversary) : Keyed WLog := Prod.snd <$> A.serve (answer M G) []
def play (n : ℕ) (A : Adversary) : Closed WLog := Prod.fst <$> (run M G A).serve (store (S G) n) ([], [])
def finder (n : ℕ) (A : Adversary) : Closed ((Bytes × Bytes) × (Bytes × Bytes)) := do
  let xs := (← play M G n A).flatMap (·.1.inputs M)
  pure (((xs ×ˢ xs).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2).getD (([], []), ([], [])))

/-- **Safety and finality in all settings.** A fork among trusted headers, evidence against an innocent member, or a
trusted header other than genesis under no finalized one needs a forgery under one of the n honest keys or a collision of the hash. -/
def Safety : Prop := ∀ (M : Mode) (G : Setting) (n : ℕ) (A : Adversary), M.Fits → 2 ≤ G.length →
  chance ((fun L => Forked G L.calls ∨ Framed L.calls ∨ ∃ h, Trusted L.calls h ∧ ¬ FinalUnder G L.calls h) <$>
      play M G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run M G A)) + (S G).coll (finder M G n A)
/-- **The same from a checkpoint,** with each step judged at its own time. -/
def StartSafety : Prop := ∀ (M : Mode) (G : Setting) (n : ℕ) (A : Adversary), M.Fits → 2 ≤ G.length →
  chance ((fun L => (∃ z x y, From L.calls z x ∧ From L.calls z y ∧ ¬ Above G L.calls x y ∧
      ¬ Above G L.calls y x) ∨ (∃ z h, From L.calls z h ∧ ¬ FinalFrom G L.calls z h) ∨ Framed L.calls) <$>
      play M G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run M G A)) + (S G).coll (finder M G n A)
def WCall.signs : WCall → Bool
  | .base c => c.signs
  | _ => false
/-- The forger asks its signer no more often than the adversary asks the honest keys for signatures. -/
def FewQueries : Prop := ∀ (M : Mode) (G : Setting) (n i m : ℕ) (A : Adversary) (pk : Bytes), A.Calls WCall.signs m →
  (forger (S G) n i (run M G A) pk).Calls Sum.isRight m
/-- If each term in which a header was accepted has few faulty members, every accepted header is trusted. -/
def AllTrusted : Prop := ∀ (M : Mode) (G : Setting) (n : ℕ) (A : Adversary),
  ∀ L ∈ (Env.closed.law (play M G n A)).support,
    (∀ T h, Accepted L.calls T h → Few L.calls T) → ∀ T h, Accepted L.calls T h → Trusted L.calls h

end Wide
end Consensus
