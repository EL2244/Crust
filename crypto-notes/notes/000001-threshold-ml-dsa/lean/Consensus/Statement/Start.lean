import Consensus.Statement.Side
/-! # Trust from a checkpoint

A node or client may start from a header z that it takes from a source it trusts.
A start has use only if it is a turn at height 0 or at the end of an epoch: from another header nothing more is
trusted, outside the bound. The claims below ask nothing of what lies under z, and judge each step at its own time: a term counts if it had
few faulty members when the header was accepted, whatever leaks later. They do not say that z is true. The game lets
the adversary make any header the turn of a term: it launches a committee of keys that it holds and has z accepted
there. -/
noncomputable section
namespace Consensus
open Common Classical Finset

variable (G : Setting) (n : ℕ) (log : Log) (z : Header)

/-- The headers trusted from z: z itself, a header accepted in a term whose turn is trusted from z at a time when the
term had few faulty members, a header accepted on attestations of a quorum in such a term once it is settled, and the
parent of a header other than z that is trusted from z. -/
inductive From : Header → Prop
  | start : From z
  | few {T h early} : From T.turn → early <:+ log → Accepted early T h → Few early T → From h
  | settled {T h c} : From T.turn → Did log (.accept T h (.attested c)) → quorum T.size ≤ c.length → Settled log T →
      From h
  | parent {x y} : From x → x ≠ z → Did log (.fetch x y) → From y
/-- The headers that finality covers from z: z itself, and each header that lies between the turn of a term and a shown
header x whose proposal a quorum A of the term's members finalized at a time when it had few faulty members. The term fits,
and its turn is itself covered. Of A, only the members whose key was honest and had not leaked by then must have cast the finalize vote. -/
inductive FinalFrom : Header → Prop
  | start : FinalFrom z
  | under {K : Term} {early : Log} {x h : Header} {p : Proposal} {A : Finset ℕ} : FinalFrom K.turn → K.Fits (S G) →
      early <:+ log → Few early K → p.payload = (digest (S G) x).1 → quorum K.size ≤ A.card → (∀ j ∈ A, j < K.size) →
      (∀ j ∈ A, ∀ i, Holds log K j i → ¬ Did early (.corrupt i) → ∃ g, Did early (.vote i K j (.finalize p) g)) →
      Shown log x → Above G log K.turn h → Above G log h x → FinalFrom h

/-- **Safety and finality from a checkpoint.** For any start z, two headers trusted from z lie on one chain, each is
covered from z, and no evidence passes against an innocent member, all outside the one bound of Safety. -/
def StartSafety : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => (∃ z x y, From log z x ∧ From log z y ∧ ¬ Above G log x y ∧ ¬ Above G log y x) ∨
      (∃ z h, From log z h ∧ ¬ FinalFrom G log z h) ∨ Framed log) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)
/-- Each header that was trusted at some time of a run is trusted from the launched genesis. So trust from z holds the
first notion as the case of genesis. -/
def OnceFrom : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), ∀ log ∈ (Env.closed.law (play G n A)).support,
  ∀ h, Once log h → ∃ g, Did log (.launch g) ∧ From log g h

/-- Where each trusted header is covered, as StartSafety gives outside its bound, what is trusted from a start that is
itself trusted from z is trusted from z. So clients of two starts on one chain of trust agree. -/
def FromJoins : Prop := ∀ (G : Setting) (log : Log), (∀ z h, From log z h → FinalFrom G log z h) →
  ∀ z z' h, From log z z' → From log z' h → From log z h

/-- The headers that a strict party enters from z: each on attestations of a quorum, in a term that it entered before and
that had few faulty members when the header was accepted or is settled. Nothing is asked of other terms. -/
inductive Entered : Header → Prop
  | start : Entered z
  | turn {T h c early} : Entered T.turn → early <:+ log → Did early (.accept T h (.attested c)) →
      quorum T.size ≤ c.length → Few early T ∨ Settled log T → Entered h
/-- A remark: each header that a strict party enters from z is trusted from z, by the definitions. -/
def EnteredFrom : Prop := ∀ (log : Log) (z h : Header), Entered log z h → From log z h

/-- **The joint event.** A fork among trusted headers, evidence against an innocent member, or a trusted header other than genesis under no
finalized header, all at the one bound of Safety. -/
def JointSafety : Prop := ∀ (G : Setting) (n : ℕ) (A : Adversary), 2 ≤ G.length →
  chance ((fun log => Forked G log ∨ Framed log ∨ ∃ h, Trusted log h ∧ ¬ FinalUnder G log h) <$> play G n A) ≤
    ∑ i ∈ range n, (S G).euf (forger (S G) n i (run G A)) + (S G).coll (finder G n A)

end Consensus
