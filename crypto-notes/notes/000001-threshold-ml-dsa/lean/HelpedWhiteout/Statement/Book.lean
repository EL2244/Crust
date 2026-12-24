import Mathlib
/-! # The public states of helped Whiteout, and the count that bounds a key

A key may leak a bounded load at each complex root of `X^256 + 1`. Each holder keeps a *ledger* on its disk: a sum for each root and a
set of triples for the batches that are open. A batch of nonces is made by `m` holders for one set of signers. At Deal each maker takes over
the ledger of the order, which must be no smaller than its own, and reserves the peak load for each place of the batch. At Close a
signer reports what it answered, and each holder settles the batch at the largest of `f + 1` reports.

This file holds all that is public in the parties' states, as a machine. The game of `Statement.Game` runs it: `Ok` has the tests of a step
and `next` its effect. `Ideal` has what nonces, digests and tags give but for a small chance.

- *Disks.* A state of a disk holds a digest of the state before it. Here it is the list of all ledgers up to it, newest first. A write
  compares the whole state, and the process ends if the disk holds another. The adversary may set a disk to any state that was ever
  written on it.
- *Processes.* A process reads its disk at its start. Its nonce, tokens and reports lie in its memory, which no move copies.
- *History.* The log, and the mark `old` of a process, record what happened. No test of a party reads them.

Each rule has a switch, so that controls can show what fails without it. `compare` and `unlisted` serve `Shares` alone, and `stored` is
spare, since only signers close. The game keeps all rules. -/
noncomputable section
namespace HelpedWhiteout.Book
open Classical Finset Function

/-- The threshold, the bound `f` on corruption, the number `m` of makers, the largest batch, the peak load `E` of one session, the limit of a
ledger, the unit `u` of a report, and the corrupt set. -/
structure Board (n : ℕ) where (T f m most E cap u : ℕ) (C : Finset (Fin n))
section Types
variable (n : ℕ) (D ι X Y : Type)
/-- An open batch in a ledger: its name, its signers and its number of places. `D` is the type of digests and nonces. -/
structure Triple where (rid : D) (S : Finset (Fin n)) (K : ℕ)
/-- A sum for each root in `ι`, and the open batches. -/
structure Ledger where (U : ι → ℕ) (O : Finset (Triple n D))
/-- An order, the request of Deal: makers, signers, the number of places, a nonce for each maker, and one ledger. A row of values has an
entry for each party. Tests read the entries of the set, while digests, masks and equality read all entries, which gives the adversary more. -/
structure Order where (M S : Finset (Fin n)) (K : ℕ) (nonce : Fin n → D) (led : Ledger n D ι)
/-- An order with its digest. -/
structure Batch extends Order n D ι where (rid : D)
/-- The request that Reveal binds: a batch, a place, the digests of the signers' tokens, and the rest (`μ` and the sum). -/
structure Request where (rid : D) (k : ℕ) (L : Fin n → D) (rest : X)
/-- A state of a disk. -/
abbrev Saved := List (Ledger n D ι)
structure Token where (cm : D) (bound : Option (Request n D X))
/-- What a process keeps of a batch that it dealt. `ready` says that the helpers' tags were true. A helper holds no token, and keeps the batch only to
test the tags of all makers. -/
structure Held where (b : Batch n D ι) (ready : Bool) (token : ℕ → Option (Token n D X)) (report : ι → ℕ)
/-- A process of party `i`, with the state that it last read or wrote. It is old if it began before the last restore of its disk. -/
structure Proc where (i : Fin n) (last : Saved n D ι) (nonce : Option D) (held : D → Option (Held n D ι X)) (old : Bool)
/-- `dealt` is the write of a Deal and `wrote` any other write. `bound` holds the approved message, of the type `Y`. `answered` holds the load of
the challenge that true openings gave. `sure` says that the tags of all other makers were true. -/
inductive Event
  | restore (i : Fin n) | hello (i : Fin n) (x : D) | wrote (i : Fin n) (sv : Saved n D ι)
  | dealt (i : Fin n) (b : Batch n D ι) (sv : Saved n D ι) (old : Bool) | sure (i : Fin n) (b : Batch n D ι)
  | bound (i : Fin n) (b : Batch n D ι) (msg : Y) (rq : Request n D X) | answered (i : Fin n) (rq : Request n D X) (e : ι → ℕ)
  | closed (i : Fin n) (rid : D) (rep : ι → ℕ)
/-- The processes by number, the state that each disk holds, and the history, newest first. -/
structure State where (procs : ℕ → Option (Proc n D ι X)) (disk : Fin n → Saved n D ι) (log : List (Event n D ι X Y))
/-- Each move names a process by its number, and Start replaces what the number held. A Deal that finds no room writes the order's
ledger if `keep` holds, and `cm` gives the digests of new tokens. Admit tests the tags of the helpers, or of all other makers. An Answer has the
load of its challenge, or none if an opening was false. Settle has a set of parties with their reports, or none. -/
inductive Move
  | start (p : ℕ) (i : Fin n) | restore (i : Fin n) (sv : Saved n D ι) | hello (p : ℕ) (x : D)
  | deal (p : ℕ) (b : Batch n D ι) (keep : Bool) (cm : ℕ → D) | admit (p : ℕ) (rid : D) (all : Bool)
  | reveal (p : ℕ) (msg : Y) (rq : Request n D X) | answer (p : ℕ) (rid : D) (k : ℕ) (e : Option (ι → ℕ))
  | close (p : ℕ) (rid : D) | settle (p : ℕ) (t : Triple n D) (R : Option (Finset (Fin n) × (Fin n → ι → ℕ)))
end Types
/-- The rules under test: the order's sums are no smaller; its triples hold the party's; there is room for the reserve; a Deal spends
the nonce; a write compares the state; a token binds once; false openings cost the peak; so does a bound token at Close; Close
erases; `f + 1` parties report; they are signers of the stored triple; the largest report counts; Settle drops one triple. The last
five are ideal: a nonce is new; no order listed it before; two orders have two digests; helpers' tags and reports are true. -/
inductive Rule
  | merge | union | room | spend | compare | once | spoil | pending | erase | quorum | stored | largest | single
  | fresh | unlisted | apart | helpers | reports
  deriving DecidableEq
variable {n : ℕ} {D ι X Y : Type} (B : Board n) (keeps : Rule → Bool) (s : State n D ι X Y)
def Ledger.empty : Ledger n D ι := ⟨0, ∅⟩
def State.start : State n D ι X Y := ⟨fun _ => none, fun _ => [.empty], []⟩
def Proc.led (a : Proc n D ι X) : Ledger n D ι := a.last.headD .empty
def Batch.triple (b : Batch n D ι) : Triple n D := ⟨b.rid, b.S, b.K⟩
/-- The parties whose tags Admit tests at party `i`. -/
def Batch.senders (b : Batch n D ι) (i : Fin n) (all : Bool) : Finset (Fin n) := if all then b.M.erase i else b.M \ b.S
/-- The tests on the form of an order. -/
def Board.Shape (r : Order n D ι) : Prop :=
  #r.M = B.m ∧ B.T ≤ #r.S ∧ r.S ⊆ r.M ∧ (1 ≤ r.K ∧ r.K ≤ B.most) ∧ ∀ t ∈ r.led.O, 1 ≤ t.K ∧ t.K ≤ B.most
/-- The ledger has room for the peak load at each place of each open batch and of the new one. -/
def Board.Room (r : Order n D ι) : Prop := ∀ j, r.led.U j + B.E * (∑ t ∈ r.led.O, t.K + r.K) ≤ B.cap
/-- What a process reports at Close: its sums, with the peak for each token that is bound, in units of `u` and rounded up. -/
def Held.closing (h : Held n D ι X) (j : ι) : ℕ :=
  (h.report j + if keeps .pending then B.E * #{k ∈ range h.b.K | ∃ t ∈ h.token k, t.bound ≠ none} else 0) ⌈/⌉ B.u
/-- What Settle adds: the largest report, and at most the reserve. -/
def settled (t : Triple n D) (R : Option (Finset (Fin n) × (Fin n → ι → ℕ))) (j : ι) : ℕ :=
  R.elim (B.E * t.K) fun x => min (B.u * if keeps .largest then x.1.sup (x.2 · j) else sInf ((x.2 · j) '' x.1)) (B.E * t.K)
/-- The tests of a step. -/
def Ok : Move n D ι X Y → Prop
  | .start _ i => i ∉ B.C
  | .restore i sv => sv = [.empty] ∨ .wrote i sv ∈ s.log ∨ ∃ b o, .dealt i b sv o ∈ s.log
  | .hello p _ => s.procs p ≠ none
  | .deal p b _ _ => ∃ a ∈ s.procs p, B.Shape b.toOrder ∧ a.i ∈ b.M ∧ a.nonce = some (b.nonce a.i) ∧
      (keeps .merge → ∀ j, a.led.U j ≤ b.led.U j) ∧ (keeps .union → a.led.O ⊆ b.led.O)
  | .admit p rid _ => ∃ a ∈ s.procs p, a.held rid ≠ none
  | .reveal p _ rq => ∃ a ∈ s.procs p, ∃ h ∈ a.held rq.rid, h.ready ∧ ∃ t ∈ h.token rq.k,
      (keeps .once → t.bound = none) ∧ t.cm = rq.L a.i
  | .answer p rid k _ => ∃ a ∈ s.procs p, ∃ h ∈ a.held rid, ∃ t ∈ h.token k, t.bound ≠ none
  | .close p rid => ∃ a ∈ s.procs p, ∃ h ∈ a.held rid, a.i ∈ h.b.S
  | .settle p t R => ∃ a ∈ s.procs p, t ∈ a.led.O ∧ ∀ x ∈ R, (keeps .quorum → B.f < #x.1) ∧ (keeps .stored → x.1 ⊆ t.S)
/-- A Deal that passed its tests finds room and writes. -/
def Deals (p : ℕ) (b : Batch n D ι) : Prop := (keeps .room → B.Room b.toOrder) ∧ ∀ a ∈ s.procs p, keeps .compare → s.disk a.i = a.last
/-- What nonces, digests and tags give. -/
def Ideal : Move n D ι X Y → Prop
  | .hello p x => ∀ a ∈ s.procs p, (keeps .fresh → .hello a.i x ∉ s.log) ∧
      (keeps .unlisted → ∀ j b sv o, .dealt j b sv o ∈ s.log → b.nonce a.i ≠ x)
  | .deal p b _ _ => keeps .apart → Deals B keeps s p b → ∀ j b' sv o, .dealt j b' sv o ∈ s.log → b'.rid = b.rid → b' = b
  | .admit p rid all => keeps .helpers → ∀ a ∈ s.procs p, ∀ h ∈ a.held rid, ∀ j ∈ h.b.senders a.i all \ B.C,
      ∃ b sv o, .dealt j b sv o ∈ s.log ∧ b.rid = rid
  | .settle _ t R => keeps .reports → ∀ x ∈ R, ∀ i ∈ x.1 \ B.C, .closed i t.rid (x.2 i) ∈ s.log
  | _ => True
def State.put (p : ℕ) (a : Proc n D ι X) (e : List (Event n D ι X Y) := []) : State n D ι X Y :=
  { s with procs := update s.procs p (some a), log := e ++ s.log }
/-- A write replaces the state that the process last read or wrote. The process ends if the disk holds another. -/
def State.write (p : ℕ) (a : Proc n D ι X) (l : Ledger n D ι) (e : Saved n D ι → Event n D ι X Y) : State n D ι X Y :=
  if keeps .compare → s.disk a.i = a.last then
    { s.put p { a with last := l :: a.last } [e (l :: a.last)] with disk := update s.disk a.i (l :: a.last) }
  else { s with procs := update s.procs p none }
def Proc.hold (a : Proc n D ι X) (rid : D) (h : Option (Held n D ι X)) : Proc n D ι X := { a with held := update a.held rid h }
/-- A step on what a process keeps of a batch. -/
def State.onHeld (p : ℕ) (rid : D) (f : Proc n D ι X → Held n D ι X → State n D ι X Y) : State n D ι X Y :=
  (s.procs p).elim s fun a => (a.held rid).elim s (f a)
/-- The effect of a step. -/
def next : Move n D ι X Y → State n D ι X Y
  | .start p i => s.put p ⟨i, s.disk i, none, fun _ => none, false⟩
  | .restore i sv => ⟨fun p => (s.procs p).map fun a => { a with old := a.old || a.i = i }, update s.disk i sv, .restore i :: s.log⟩
  | .hello p x => (s.procs p).elim s fun a => s.put p { a with nonce := x } [.hello a.i x]
  | .deal p b keep cm => (s.procs p).elim s fun a =>
      let a := { a with nonce := if keeps .spend then none else a.nonce }
      if keeps .room → B.Room b.toOrder then
        s.write keeps p (a.hold b.rid (some ⟨b, false, fun k => if a.i ∈ b.S ∧ k < b.K then some ⟨cm k, none⟩ else none, 0⟩))
          ⟨b.led.U, insert b.triple b.led.O⟩ (.dealt a.i b · a.old)
      else if keep then s.write keeps p a b.led (.wrote a.i) else s.put p a
  | .admit p rid all => s.onHeld p rid fun a h => s.put p (a.hold rid (some { h with ready := true })) (if all then [.sure a.i h.b] else [])
  | .reveal p msg rq => s.onHeld p rq.rid fun a h =>
      s.put p (a.hold rq.rid (some { h with token := update h.token rq.k (some ⟨rq.L a.i, rq⟩) })) [.bound a.i h.b msg rq]
  | .answer p rid k e => s.onHeld p rid fun a h => ((h.token k).bind (·.bound)).elim s fun rq =>
      s.put p (a.hold rid (some { h with
        token := update h.token k none, report := h.report + e.getD fun _ => if keeps .spoil then B.E else 0 }))
        (e.toList.map (.answered a.i rq))
  | .close p rid => s.onHeld p rid fun a h =>
      s.put p (if keeps .erase then a.hold rid none else a) [.closed a.i rid (h.closing B keeps)]
  | .settle p t R => (s.procs p).elim s fun a => s.write keeps p a
      ⟨a.led.U + settled B keeps t R, if keeps .single then a.led.O.erase t else a.led.O.filter (·.rid ≠ t.rid)⟩ (.wrote a.i)
inductive Reach : State n D ι X Y → Prop
  | start : Reach .start
  | step {s : State n D ι X Y} (x : Move n D ι X Y) : Reach s → Ok B keeps s x → Ideal B keeps s x → Reach (next B keeps s x)

/-! ## The premise on disks -/
variable (l : List (Event n D ι X Y))
/-- All honest makers have written the batch's triple in a Deal of their own. -/
def Dealt (b : Batch n D ι) : Prop := (b.M \ B.C).Nonempty ∧ ∀ j ∈ b.M \ B.C, ∃ sv o, .dealt j b sv o ∈ l
/-- One line deals `b` and then `b'`: the state that a party wrote in its Deal of `b'` descends from the one that it wrote in its Deal of `b`. -/
def InTurn (b b' : Batch n D ι) : Prop := ∃ j sv o sv' o', .dealt j b sv o ∈ l ∧ .dealt j b' sv' o' ∈ l ∧ sv <:+ sv'.tail
/-- **The premise.** The dealt batches can be numbered so that each two neighbours were dealt in turn on one line. The list may hold
more than these, which only makes the premise easier to meet. -/
def Lined : Prop := ∃ bs : List (Batch n D ι), (∀ b, Dealt B l b → b ∈ bs) ∧ bs.IsChain (InTurn l)
/-- At most `g` honest disks were ever set back. -/
def Steady (g : ℕ) : Prop := #{j | j ∉ B.C ∧ .restore j ∈ l} ≤ g
/-- Party `j` recovers from a restore until a batch is dealt that lists a nonce which it drew after the restore. -/
def Recovering (j : Fin n) : Prop := ∃ l₁ l₂, l = l₁ ++ .restore j :: l₂ ∧ ¬ ∃ b, Dealt B l b ∧ j ∈ b.M ∧ .hello j (b.nonce j) ∈ l₁
/-- At most `g` honest parties recover at any time, and no old process deals. -/
def Recovers (g : ℕ) : Prop :=
  (∀ l', l' <:+ l → #{j | j ∉ B.C ∧ Recovering B l' j} ≤ g) ∧ ∀ j b sv o, .dealt j b sv o ∈ l → o = false
/-- One of the two rules that an operator can keep, at `2 m > n + f + g`. -/
def Tended : Prop := ∃ g, n + B.f + g < 2 * B.m ∧ (Steady B l g ∨ Recovers B l g)

/-! ## The claims -/
/-- All honest signers of a batch have bound the request. Only requests with an honest signer count. -/
def Complete (rq : Request n D X) : Prop :=
  ∃ b : Batch n D ι, b.rid = rq.rid ∧ (b.S \ B.C).Nonempty ∧ ∀ i ∈ b.S \ B.C, ∃ msg, .bound i b msg rq ∈ l
/-- At each root the loads of all complete requests stay within the limit. A load `w` lies under the peak, and under the load of each
challenge that a party answered. So a complete request counts at the least load that a party answered, and at the peak if nobody did. -/
def Within : Prop := ∀ (j : ι) (F : Finset (Request n D X)) (w : Request n D X → ℕ), (∀ rq ∈ F, Complete B l rq) →
  (∀ rq, w rq ≤ B.E) → (∀ i rq e, .answered i rq e ∈ l → w rq ≤ e j) → ∑ rq ∈ F, w rq ≤ B.cap
def Board.Sound : Prop := #B.C ≤ B.f ∧ B.f < B.T ∧ 0 < B.u
/-- **The count.** Under the premise, one ledger bounds the key. -/
def Counts : Prop := ∀ (n : ℕ) (D ι X Y : Type) (B : Board n), B.Sound → ∀ s : State n D ι X Y, Reach B keeps s →
  Lined B s.log → Within B s.log
/-- **Two batches share an honest maker.** Under either rule of an operator the premise holds. -/
def Shares : Prop := ∀ (n : ℕ) (D ι X Y : Type) (B : Board n), B.Sound → ∀ s : State n D ι X Y, Reach B keeps s →
  Tended B s.log → Lined B s.log
/-- A party that holds true tags of all other makers knows that the batch is dealt. -/
def Knows : Prop := ∀ (n : ℕ) (D ι X Y : Type) (B : Board n), B.Sound → ∀ s : State n D ι X Y, Reach B keeps s →
  ∀ i b, .sure i b ∈ s.log → Dealt B s.log b
/-- A party has recovered once a process that began after the last restore of its disk has dealt a batch and holds true tags of all
other makers. -/
def Caught : Prop := ∀ (n : ℕ) (D ι X Y : Type) (B : Board n), B.Sound → ∀ s : State n D ι X Y, Reach B keeps s →
  ∀ i b sv (l₁ l₂ : List (Event n D ι X Y)), s.log = l₁ ++ .restore i :: l₂ → .restore i ∉ l₁ → .dealt i b sv false ∈ l₁ →
    .sure i b ∈ l₁ → ¬ Recovering B s.log i
/-- All rules hold. -/
abbrev all : Rule → Bool := fun _ => true
end HelpedWhiteout.Book
