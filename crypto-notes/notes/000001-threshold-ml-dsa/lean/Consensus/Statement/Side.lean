import Consensus.Statement.Game
/-! # A signer beside the chain

A signer beside consensus signs digests of headers, so that a client reads one signature in place of a list. Before an
honest signer takes part, it asks its node whether the node holds a header with that digest. This file adds that test to
the game of lists. The signer holds no vote key, so it is part of the adversary, which may have vote keys sign its
vouches and endorsements by the call `other`. What the claims below leave to the signer is one event: a client accepts
a header on which no test passed at a time when the premises held. These claims are stated on the first game, with one
view for each leader and full tests, and not on the game of all settings in `Consensus.Statement.Wide`. -/
noncomputable section
namespace Consensus
open Common Classical Finset

variable (G : Setting) (n : ℕ) (log : Log)

/-! ## Trust at the time of acceptance -/

/-- The header was trusted at some time of the run. The premises on its term may have failed since. -/
def Once (h : Header) : Prop := ∃ early, early <:+ log ∧ Trusted early h
/-- **Lasting safety.** Two headers that were trusted at any times of the run lie on one valid chain, outside the bound
of Safety. So keys that leak after a header was accepted do not undo its place on the chain. -/
def Lasting : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => ∃ x y, Once log x ∧ Once log y ∧ ¬ Above G log x y ∧ ¬ Above G log y x) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)
/-- The header is off the chain, in one of three ways: it was never trusted at any time of the run; it is not covered
by finality (`FinalUnder`); or some header that was trusted at some time lies neither above it nor below it. -/
def Off (h : Header) : Prop :=
  ¬ Once log h ∨ ¬ FinalUnder G log h ∨ ∃ x, Once log x ∧ ¬ Above G log x h ∧ ¬ Above G log h x

/-! ## The test of a node -/

/-- The test that a node makes: it holds a header with this digest, which it entered on attestations of a quorum, or
accepted in a term that it entered so. The game keeps one log for all honest parties and the test searches it, so what any of them entered or accepted counts. A
node that searches its own calls only refuses more. -/
def Held (d : Digest) : Prop := ∃ h, digest (S G) h = d ∧ (Strict log h ∨ ∃ T, Strict log T.turn ∧ Accepted log T h)
/-- The premises at the time of a test. Each term that was entered strictly is settled or has few faulty members. A term
in which a header with this digest was accepted has few faulty members, unless that header was itself entered strictly.
Nothing is asked of later times. -/
def Covered (d : Digest) : Prop :=
  (∀ T h, Strict log T.turn → Accepted log T h → Few log T ∨ Settled log T) ∧
    ∀ T h, digest (S G) h = d → Strict log T.turn → Accepted log T h → Strict log h ∨ Few log T

variable {ι α : Type}
/-- The calls of the game of lists, and a test of a digest under a name that the caller gives it. -/
abbrev Ask (ι : Type) := Call ⊕ ι × Digest
abbrev Ask.Reply : Ask ι → Type := Two (fun _ => Option Bytes) fun _ => Bool
/-- The log of the chain, and the tests that passed, each with the log at its time. -/
abbrev Record (ι : Type) := Log × List (ι × Digest × Log)
def sideAnswer : (x : Ask ι) → Record ι → Keyed (x.Reply × Record ι)
  | .inl c, (log, tests) => (fun r => (r.1, r.2, tests)) <$> answer G c log
  | .inr (a, d), (log, tests) => pure (if Held G log d then (true, log, (a, d, log) :: tests) else (false, log, tests))
/-- The adversary, with the signer inside it, outputs the header that a client accepts. -/
abbrev SideAdversary (ι α : Type) := Prog (Ask ι) Ask.Reply (Header × α)
def sideRun (A : SideAdversary ι α) : Keyed ((Header × α) × Record ι) := A.serve (sideAnswer G) ([], [])
def sidePlay (A : SideAdversary ι α) : Closed ((Header × α) × Record ι) :=
  Prod.fst <$> (sideRun G A).serve (store (S G) n) ([], [])
/-- The finder of collisions compares the client's header too. -/
def sideFinder (A : SideAdversary ι α) : Closed ((Bytes × Bytes) × (Bytes × Bytes)) := do
  let r ← sidePlay G n A
  let xs := hd r.1.1 :: r.2.1.flatMap (·.1.inputs)
  pure (((xs ×ˢ xs).find? fun x => x.1 ≠ x.2 ∧ G.hash x.1.1 x.1.2 = G.hash x.2.1 x.2.2).getD (([], []), ([], [])))
/-- A test on the digest of the header passed at a time when the premises held. -/
def Tested (h : Header) (tests : List (ι × Digest × Log)) : Prop :=
  ∃ a early, (a, digest (S G) h, early) ∈ tests ∧ Covered G early (digest (S G) h)

/-- **A client of any signer.** A header on whose digest a test passed, while the premises held, is off the chain only
by a forgery under one of the n honest vote keys or a collision of the hash. -/
def SideClient : Prop := ∀ (G : Setting) (n : ℕ) (ι α : Type) (A : SideAdversary ι α), 2 ≤ G.length →
  chance ((fun r => Tested G r.1.1 r.2.2 ∧ Off G r.2.1 r.1.1) <$> sidePlay G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (sideRun G A)) + (S G).coll (sideFinder G n A)

end Consensus
