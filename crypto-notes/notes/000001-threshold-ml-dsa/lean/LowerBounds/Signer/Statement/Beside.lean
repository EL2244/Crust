import LowerBounds.Signer.Statement.Simplex
/-! # A signer beside Simplex, and its adversary

Each party runs Simplex and a *signer*, which is any code. In each tick a party sends one *packet* to each party: its
post in Simplex and a message of the signer. A share that rides on a vote is a message in the vote's packet. A vote
counts with no message beside it, so a vote with no share is valid. The signer reads votes as the plain list of voters
and subjects in its party's Simplex state. So a copy of its code runs on any votes that it is fed, which is the sense in
which it reads votes only as evidence. The signer chooses the payloads of its party's proposals and steers Simplex in no
other way: it neither delays nor bars a vote. A *world* is the first state of each signer, which holds its keys, its
prepared values and all its coins.

**The adversary** does not read the world. It corrupts a set of parties and sets the tick at which each packet
arrives, from the tick of sending and the two ends alone. A corrupt party runs the honest code on the packets that it
chooses to read, and may hold back the post or the message that the code sends. It may add any proposals, any votes of
corrupt parties and any votes that it has received. The adversary also runs a *copy* of each corrupt party's code. The
copy reads all that arrives at the party, with further votes of the adversary's choice that nobody need have cast, and
sends nothing. -/
noncomputable section
namespace LowerBounds.Signer.Lag
open Classical Finset Function

/-- A signer with states `S` and messages `M`. A step reads the tick, the party's Simplex state after this tick's rules,
and the messages that arrive, by tick of sending and sender. `holds s b` says that `s` holds the signature on `b`. -/
structure Design (P Pay : Type) where
  (S M : Type)
  pay : P → S → ℕ → Block Pay → Pay
  step : P → ℕ → Node P Pay → (ℕ → P → Option M) → S → S × (P → Option M)
  holds : S → Block Pay → Prop

/-- The adversary. A packet from `a` to `d` of tick `s` arrives at `net s a d`. In tick `t` a corrupt `p` reads the
packets of `a` if `hear t p a`. It sends its code's post to `d` if `keep t p d` and its signer's message if `tell t p d`,
and adds `extra t p d`, which may read its Simplex state. Its copy is fed the votes `fake t p`, which may read the copy's
Simplex state. -/
structure Adversary (P Pay : Type) where
  bad : Finset P
  net : ℕ → P → P → ℕ
  later : ∀ s a d, s < net s a d
  (hear keep tell : ℕ → P → P → Prop)
  extra : ℕ → P → P → Node P Pay → Post P Pay
  fake : ℕ → P → Node P Pay → Set (P × Vote Pay)

variable {P Pay : Type} (R : Simplex P) (D : Design P Pay) (A : Adversary P Pay)

/-- A post in Simplex and a message of the signer. -/
abbrev Packet := Post P Pay × Option D.M

/-- The empty packet. -/
def Packet.none : Packet D := (⟨∅, ∅⟩, Option.none)

/-- One tick of a party's code on the packets `inb`, by tick of sending and sender, and the further votes `more`. -/
def act (p : P) (t : ℕ) (inb : ℕ → P → Packet D) (more : Set (P × Vote Pay)) (s : Node P Pay × D.S) :
    (Node P Pay × D.S) × (P → Packet D) :=
  let n := R.step p t (D.pay p s.2) {e | ∃ u, e.2 ∈ (inb u e.1).1.props} ({e | ∃ u a, e ∈ (inb u a).1.votes} ∪ more) s.1
  let z := D.step p t n.1 (fun u a => (inb u a).2) s.2
  ((n.1, z.1), fun d => (n.2, z.2 d))

/-- The states of the parties and of the copies, and the packets sent so far, by tick, sender and addressee. -/
structure Cfg where
  (st copy : P → Node P Pay × D.S)
  sent : ℕ → P → P → Packet D

/-- What a corrupt party `p` with the Simplex state `n` sends to `d`, if its code sends `k`. -/
def Adversary.send (t : ℕ) (p d : P) (n : Node P Pay) (k : Packet D) : Packet D :=
  let k' : Post P Pay := if A.keep t p d then k.1 else ⟨∅, ∅⟩
  let x := A.extra t p d n
  (⟨k'.props ∪ x.props, k'.votes ∪ {e ∈ x.votes | e.1 ∈ A.bad ∨ e ∈ n.seen}⟩, if A.tell t p d then k.2 else none)

/-- Tick `t`. -/
def tick (t : ℕ) (c : Cfg D) : Cfg D :=
  let inb := fun p u a => if A.net u a p = t then c.sent u a p else .none D
  let r := fun p => act R D p t (fun u a => if p ∈ A.bad ∧ ¬ A.hear t p a then .none D else inb p u a) ∅ (c.st p)
  { st := fun p => (r p).1
    copy := fun p => (act R D p t (inb p) (A.fake t p (c.copy p).1) (c.copy p)).1
    sent := update c.sent t fun p d => if p ∈ A.bad then A.send D t p d (r p).1.1 ((r p).2 d) else (r p).2 d }

/-- The run in the world `ω`, up to the start of a tick. -/
def run (ω : P → D.S) : ℕ → Cfg D
  | 0 => ⟨fun p => (.start, ω p), fun p => (.start, ω p), fun _ _ _ => .none D⟩
  | t + 1 => tick R D A t (run ω t)

/-- The state of party `p` at the end of tick `t`. -/
def state (ω : P → D.S) (t : ℕ) (p : P) : Node P Pay × D.S := (run R D A ω (t + 1)).st p

/-- The state of the copy of `p` at the end of tick `t`. -/
def copy (ω : P → D.S) (t : ℕ) (p : P) : Node P Pay × D.S := (run R D A ω (t + 1)).copy p

/-- The block `b` is final in tick `t`: an honest party has `2f + 1` votes to finalize `b` or a descendant of it. -/
def Final (ω : P → D.S) (t : ℕ) (b : Block Pay) : Prop :=
  ∃ b', b.Below b' ∧ ∃ p ∉ A.bad, R.Quorum (state R D A ω t p).1.seen (.finalize b')

/-- **Safety of Simplex.** With `N = 3f + 1` and at most `f` corrupt parties, final blocks lie on one chain. -/
def Safety : Prop :=
  ∀ (P Pay : Type) [Fintype P] (R : Simplex P) (D : Design P Pay) (A : Adversary P Pay) (ω : P → D.S),
    Fintype.card P = 3 * R.f + 1 → #A.bad ≤ R.f →
    ∀ t t' b b', Final R D A ω t b → Final R D A ω t' b' → b.Below b' ∨ b'.Below b

end LowerBounds.Signer.Lag
