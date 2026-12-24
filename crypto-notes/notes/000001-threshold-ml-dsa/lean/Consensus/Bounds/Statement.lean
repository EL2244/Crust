import Mathlib
/-! # Bounds that any chain meets: the model and the claims

Six short results. None of them is special to lattices. The first two speak of runs of a distributed program, the next
two are counts, one is algebra on shares, and the last speaks of a handshake. -/
noncomputable section
namespace Consensus.Bounds
open Classical Finset

/-- The chance of an event under a uniform draw from a finite type. -/
def pr {α : Type} [Fintype α] (E : α → Prop) : ℝ := (#(univ.filter E) : ℝ) / Fintype.card α

/-! ## Runs of a distributed program -/

/-- The code of all parties. A party has a memory, which a restart clears, and a disk. It takes a step on a local input
or on a message, and sends messages. Coins, requests of users and readings of the clock are local inputs. So a list of
events fixes all coins, and the claims give no chance. Among all runs some guess a key or meet a collision, so for
real keys and digests the claims that name their bad run (`LongRange`, `LongRangeForges`, `RestoreRun`) are the ones
with content. -/
structure Code (P : Type) where
  (Memory Disk Input Message : Type)
  boot : P → Disk → Memory
  step : P → Memory × Disk → Input ⊕ (P × Message) → (Memory × Disk) × List (P × Message)
  /-- The time that an input shows. -/
  clock : Input → ℕ

variable {P : Type} {C : Code P}

/-- Each party's state, the earlier states of which a copy still exists, and all messages sent so far, each with its
sender and receiver. The network may deliver a message that was sent at any time, more than once, or never. -/
structure World (C : Code P) where
  state : P → C.Memory × C.Disk
  earlier : P → Set (C.Memory × C.Disk)
  sent : Set (P × P × C.Message)

inductive Event (C : Code P)
  | input (p : P) (i : C.Input)
  | deliver (sender p : P) (m : C.Message)
  /-- The party starts again from its current disk. -/
  | restart (p : P)
  /-- All copies of the party's earlier states are destroyed. -/
  | erase (p : P)
  /-- The party starts again from an older image of its disk, and is not told. -/
  | restore (p : P) (d : C.Disk)
  /-- Whoever holds a copy of an earlier state of the party runs the party from it. -/
  | rewind (p : P) (s : C.Memory × C.Disk)

def Event.party : Event C → P
  | .input p _ | .deliver _ p _ | .restart p | .erase p | .restore p _ | .rewind p _ => p
/-- The events of a party that follows the code and does not fail. -/
def Event.Plain : Event C → Prop
  | .input .. | .deliver .. => True
  | _ => False

/-- The states from which the party can still be run. -/
def World.copies (w : World C) (p : P) : Set (C.Memory × C.Disk) := insert (w.state p) (w.earlier p)
/-- Party p moves to a new state and sends messages. Its old state stays as a copy. -/
def World.move (w : World C) (p : P) (r : (C.Memory × C.Disk) × List (P × C.Message)) : World C where
  state := Function.update w.state p r.1
  earlier := Function.update w.earlier p (w.copies p)
  sent := w.sent ∪ {x | x.1 = p ∧ x.2 ∈ r.2}
def World.next (w : World C) : Event C → World C
  | .input p i => w.move p (C.step p (w.state p) (.inl i))
  | .deliver q p m => w.move p (C.step p (w.state p) (.inr (q, m)))
  | .restart p => w.move p ((C.boot p (w.state p).2, (w.state p).2), [])
  | .erase p => { w with earlier := Function.update w.earlier p ∅ }
  | .restore p d => w.move p ((C.boot p d, d), [])
  | .rewind p s => w.move p (s, [])
def World.Enabled (w : World C) : Event C → Prop
  | .deliver q p m => (q, p, m) ∈ w.sent
  | .restore p d => ∃ s ∈ w.copies p, s.2 = d
  | .rewind p s => s ∈ w.copies p
  | _ => True
def World.after (w : World C) (es : List (Event C)) : World C := es.foldl World.next w
/-- Each event of the list is enabled in its turn. -/
def World.Runs : World C → List (Event C) → Prop
  | _, [] => True
  | w, e :: es => w.Enabled e ∧ (w.next e).Runs es
/-- The parties of A alone act, and each follows the code. -/
def PlainOn (A : Finset P) (es : List (Event C)) : Prop := ∀ e ∈ es, e.Plain ∧ e.party ∈ A

/-- **The long-range bound.** Suppose that from the world w the parties of A alone, old members and the successors that
they may name, can run on. Let any history follow w in which no party of A erases. Then whoever holds the copies of A
sets A back to its states in w, repeats that run on the same local inputs and earlier messages, and sends each of its messages. -/
def LongRange : Prop := ∀ (P : Type) (C : Code P) (w : World C) (A : Finset P) (fork history : List (Event C)),
  PlainOn A fork → w.Runs fork → w.Runs history → (∀ p ∈ A, .erase p ∉ history) →
  let attack := (A.toList.map fun p => Event.rewind p (w.state p)) ++ fork
  (w.after history).Runs attack ∧ (w.after fork).sent ⊆ ((w.after history).after attack).sent

/-- How outsiders read a chain: some messages show that a block is final at a height, and blocks hold requests. -/
structure Ledger (C : Code P) where
  (Block Request : Type)
  shows : C.Message → ℕ → Block → Prop
  holds : Block → Request → Prop

def Final (L : Ledger C) (w : World C) (h : ℕ) (b : L.Block) : Prop := ∃ x ∈ w.sent, L.shows x.2.2 h b
/-- What everyone knows of the code: the disk on which a new party starts, and the local inputs that anyone can make,
such as coins, requests and readings of the clock. -/
structure Public (C : Code P) where
  blank : P → C.Disk
  free : C.Input → Prop
def Public.start (O : Public C) (p : P) : C.Memory × C.Disk := (C.boot p (O.blank p), O.blank p)
def Public.Free (O : Public C) (es : List (Event C)) : Prop := ∀ p i, .input p i ∈ es → O.free i
/-- All that a thief holds: the memories and disks of the old members A in the world w, the messages sent until then,
and new parties in all other places. -/
def stolen (O : Public C) (w : World C) (A : Finset P) : World C :=
  ⟨fun p => if p ∈ A then w.state p else O.start p, fun _ => ∅, w.sent⟩
/-- From what it holds, the thief runs the code on the events es, with free inputs only, to a message that shows b final at h. -/
def Forges (O : Public C) (L : Ledger C) (held : World C) (es : List (Event C)) (h : ℕ) (b : L.Block) : Prop :=
  (∀ e ∈ es, e.Plain) ∧ O.Free es ∧ held.Runs es ∧ Final L (held.after es) h b
/-- **The long-range bound, for a verifier.** Let the old members A, with successors A' that have not yet started, finalize a
block in a run of their own on free inputs. Then a thief of the states of A forges it by the same events. The verifier reads only
the message, and has no clock. The run is named, since where keys come from free coins some run also forges with no theft, by guessing them. -/
def LongRangeForges : Prop := ∀ (P : Type) (C : Code P) (O : Public C) (L : Ledger C) (w : World C) (A A' : Finset P)
  (fork : List (Event C)) (h : ℕ) (b : L.Block), (∀ p ∈ A', w.state p = O.start p) →
  PlainOn (A ∪ A') fork → O.Free fork → w.Runs fork → Final L (w.after fork) h b → Forges O L (stolen O w A) fork h b

/-- The times that the inputs of a run show, in order. -/
def times (es : List (Event C)) : List ℕ := es.filterMap fun | .input _ i => some (C.clock i) | _ => none
/-- All parties read one clock, which never runs back. Delays of messages have no bound. -/
def Forward (es : List (Event C)) : Prop := (times es).Pairwise (· ≤ ·)
/-- The events of a run in which a party follows the code. -/
def plains (es : List (Event C)) : List (Event C) := es.filter (·.Plain)

variable [Fintype P] (L : Ledger C) (w : World C) (f j : ℕ) (r : L.Request)

/-- Beside any f silent parties, the others can finalize a block that holds the request r. -/
def LiveBesideSilent : Prop := ∀ Z : Finset P, #Z = f → ∃ es h b,
  PlainOn Zᶜ es ∧ w.Runs es ∧ Forward es ∧ Final L (w.after es) h b ∧ L.holds b r
/-- Let the j parties of S be down for any time and then restart from their disks, while the f + 1 - j parties of Z stay
silent and nobody sends the request r. Then the others can finalize any height, with a block that does not hold r. -/
def LiveAfterRestart : Prop := ∀ S Z : Finset P, Disjoint S Z → #S = j → #S + #Z = f + 1 → ∀ h wait, ∃ down up b,
  let es := down ++ S.toList.map .restart ++ up
  PlainOn (S ∪ Z)ᶜ down ∧ PlainOn Zᶜ up ∧ w.Runs es ∧ Forward es ∧ (∀ t ∈ times up, wait ≤ t) ∧
    Final L (w.after es) h b ∧ ¬ L.holds b r
/-- With f corrupt parties B, which may only run copies of their own earlier states, and j parties S, which may be
restored from older disks, no height has two final blocks. -/
def SafeUnderRestore : Prop := ∀ (B S : Finset P) (es : List (Event C)), #B = f → #S = j → w.Runs es → Forward es →
  (∀ e ∈ es, e.Plain ∨ (∃ p ∈ B, ∃ s, e = .rewind p s) ∨ ∃ p ∈ S, ∃ d, e = .restore p d) →
  ∀ h b b', Final L (w.after es) h b → Final L (w.after es) h b' → b = b'

/-- **The run that forks.** From one world take a first run with U silent, and a second in which S is down, restarts and goes on at
clock readings no earlier than those of the first, with Z silent throughout. Then one run holds both, in which only the parties outside
S, Z and U are rewound and only those of S are restored. Its steps of the code are those of the two runs, each taken
once, it sends exactly their messages, and it is about twice as long at most. So it guesses no key and meets no collision
that the two honest runs, taken together, do not. With 3f + 1 parties split into j, f + 1 - j, f and the rest, the rest has f parties. -/
def RestoreRun : Prop := ∀ (P : Type) [Fintype P] (C : Code P) (w : World C) (S Z U : Finset P)
  (first down up : List (Event C)),
  let second := down ++ S.toList.map .restart ++ up
  PlainOn Uᶜ first → w.Runs first → Forward first →
  PlainOn (S ∪ Z)ᶜ down → PlainOn Zᶜ up → w.Runs second → Forward second → (∀ t ∈ times first, ∀ t' ∈ times up, t ≤ t') →
  ∃ es, w.Runs es ∧ Forward es ∧
    (∀ e ∈ es, e.Plain ∨ (∃ p ∈ (S ∪ Z ∪ U)ᶜ, ∃ s, e = .rewind p s) ∨ ∃ p ∈ S, ∃ d, e = .restore p d) ∧
    (plains es).Perm (first ++ down ++ up) ∧ es.length ≤ 2 * (first ++ second).length + Fintype.card P ∧
    (w.after es).sent = (w.after first).sent ∪ (w.after second).sent

/-- **Restarts and silent restores look alike.** Among exactly 3f + 1 parties, for each j up to f + 1, no code is live
in both senses and safe under restores. A larger committee has parties to spare and is not covered. Safety here ranges
over all runs, so it fails with no restore where two blocks share a digest: this form is for ideal digests, and
`RestoreRun` serves real ones. -/
def Restore : Prop := ∀ (P : Type) [Fintype P] (C : Code P) (L : Ledger C) (w : World C) (f j : ℕ) (r : L.Request),
  Fintype.card P = 3 * f + 1 → j ≤ f + 1 →
  LiveBesideSilent L w f r → LiveAfterRestart L w f j r → ¬ SafeUnderRestore L w f j

/-! ## Two counts -/

/-- **Short paths need long-lived keys.** A path has k keys. Key i is drawn at the time drawn i and signs at the time
used i. The first key exists at the time a, each key signs the next after that one was drawn, and the last signs at the
time b or later. Then some key lives for (b - a) / k. -/
def SkipLinks : Prop := ∀ (k : ℕ) (drawn used : ℕ → ℝ) (a b : ℝ), 0 < k → drawn 0 ≤ a →
  (∀ i, i + 1 < k → drawn (i + 1) ≤ used i) → b ≤ used (k - 1) → ∃ i < k, (b - a) / k ≤ used i - drawn i

/-- The sets of T among N members. -/
abbrev Quorum (N T : ℕ) := {S : Finset (Fin N) // #S = T}
/-- **Blame costs bits.** A certificate is a function of the signer sets of u turns (changes of committee), each a
uniform set of exactly T members. For each turn i, a
rule names a members, and errs if one of them did not sign that turn. It reads the certificate and the public record,
which may show the signer sets of the turns before i. If each rule errs with chance at most ε, then 1 - u ε is at most
the number of certificates times (C(T, a) / C(N, a))^u. While u ε is small, this is a lower bound on the length. -/
def BlameBits : Prop := ∀ (N T a u : ℕ) (Cert : Type) [Fintype Cert] (make : (Fin u → Quorum N T) → Cert)
  (blame : Fin u → (Fin u → Quorum N T) → Cert → Finset (Fin N)) (ε : ℝ), T ≤ N → (∀ i S c, #(blame i S c) = a) →
  (∀ i S S', (∀ k < i, S k = S' k) → blame i S = blame i S') →
  (∀ i, pr (fun S : Fin u → Quorum N T => ¬ blame i S (make S) ⊆ (S i).1) ≤ ε) →
  1 - u * ε ≤ Fintype.card Cert * ((T.choose a : ℝ) / N.choose a) ^ u
/-- With T = 2f + 1 and a = f + 1, the lower bound for one turn lies between 25 and 26 bits at 100 members, and between
6 and 7 bits at 25. -/
def BlameSizes : Prop :=
  (2 ^ 25 * Nat.choose 67 34 < Nat.choose 100 34 ∧ Nat.choose 100 34 < 2 ^ 26 * Nat.choose 67 34) ∧
  (2 ^ 6 * Nat.choose 17 9 < Nat.choose 25 9 ∧ Nat.choose 25 9 < 2 ^ 7 * Nat.choose 17 9)

/-! ## Votes that are shares of a response -/

/-- **A split vote shows key shares.** Nonce and key are shared on polynomials y and s of degree at most d, and a vote at
the point x under the challenge c is y(x) + c s(x). Votes at d + 1 points under one challenge, and a vote at the point i
under another challenge on the same nonce, fix the key share s(i): any nonce and key that give the same votes have the
same share there. The claim is over a field. In a product of fields the two challenges must differ by a unit. -/
def SplitVote : Prop := ∀ (F : Type) [Field F] (d : ℕ) (y s y' s' : Polynomial F) (A : Finset F) (c c' i : F),
  y.natDegree ≤ d → s.natDegree ≤ d → y'.natDegree ≤ d → s'.natDegree ≤ d → #A = d + 1 → c ≠ c' →
  (∀ x ∈ A, y.eval x + c * s.eval x = y'.eval x + c * s'.eval x) →
  y.eval i + c' * s.eval i = y'.eval i + c' * s'.eval i → s.eval i = s'.eval i

/-! ## Links that heal -/

/-- A program that calls a module and returns a value. -/
inductive Calls (X Y O : Type)
  | ret (o : O)
  | ask (x : X) (k : Y → Calls X Y O)
def Calls.run {X Y O : Type} (key : X → Y) : Calls X Y O → O
  | ret o => o
  | ask x k => (k (key x)).run key
/-- The calls that the program makes. -/
def Calls.made {X Y O : Type} (key : X → Y) : Calls X Y O → List X
  | ret _ => []
  | ask x k => x :: (k (key x)).made key

/-- One side of a handshake, as its peer meets it. The peer draws coins, sends a challenge and judges the reply. The
prover makes its reply with calls to a module that holds its key. All else that the prover holds is fixed in the
program, since an intruder has read it. The coins of the prover and of the module are fixed too. -/
structure Handshake where
  (Coins Challenge Reply Call Answer : Type)
  [finite : Fintype Coins]
  challenge : Coins → Challenge
  reply : Challenge → Calls Call Answer Reply
  accepts : Coins → Reply → Prop
attribute [instance] Handshake.finite

/-- The chance that the peer accepts when the prover's calls are answered by key. -/
def Handshake.passes (H : Handshake) (key : H.Call → H.Answer) : ℝ :=
  pr fun ω => H.accepts ω ((H.reply (H.challenge ω)).run key)
/-- The chance that the prover makes a call outside the list. -/
def Handshake.fresh (H : Handshake) (key : H.Call → H.Answer) (ahead : List H.Call) : ℝ :=
  pr fun ω => ∃ c ∈ (H.reply (H.challenge ω)).made key, c ∉ ahead
/-- What an intruder keeps from its use of the module: the answers on a list of calls, and nothing else. -/
def table {X Y : Type} (kept : List (X × Y)) (other : Y) (x : X) : Y := ((kept.find? (·.1 = x)).map (·.2)).getD other
/-- **Healing needs a fresh call.** An intruder that once had the module answer a list of calls passes later, with no
module, as often as the honest prover does under the same key, less the chance of a call outside the list. A new key is
the other way to heal. -/
def Healing : Prop := ∀ (H : Handshake) (key : H.Call → H.Answer) (ahead : List H.Call) (other : H.Answer),
  H.passes key - H.fresh key ahead ≤ H.passes (table (ahead.map fun c => (c, key c)) other)

end Consensus.Bounds
