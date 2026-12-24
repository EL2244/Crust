import Mathlib.Data.Finset.Card
import Mathlib.Order.Defs.LinearOrder

/-!
# The rule on key files, on hosts that crash

A key is made by one committee and moves to others. K holds the descriptions of committees, in the
order of the rule (the number, then the hash), P the hosts, N the sharings that runs make, and X
the public keys. A *place* is one host in one committee. A *key file* is the group's signature on
the report of a sharing. Comments name moves by numbered steps: 1 is birth, 4 the approval of a report (certify), 5 giving up, and 8 the acts of an operator
(destroy, retire). Each move is one act under
the lock of its host, and a crash may come between any two. Step 6 takes two kinds of move (take,
close) and step 7, the erasure, four (endRuns, wipeSecrets, wipeShare, remove). Nothing forces a host to make them, so the claims say what holds while it
erases, what holds once it is idle, and that it can finish.

The adversary is the network and the coordinator. It picks the next move freely, operators' acts
and crashes included. It reads and controls places, and damages shares, records, files and disks.

**Taken as given, with no reduction.** (1) An echo can be forged only for an exposed place. (2) A
key file needs one unexposed place with the mark, and (3) a dealing one unexposed place of the
source, unless a committee that got the key has more exposed places than its bound. So exposures
in different committees do not add up. (A design gives (2) and (3) only for f below its threshold.) (4) A stored share is true. (5) Two key generations give two
keys (the premise Fresh). (6) All secrets of a place lie in its record or in sessions that its host can end,
and a wipe leaves nothing. Keys that the adversary holds may live on the same hosts, with any files on committees of their own.

**More than the designs allow.** Approvals are always at hand. An open place may store any sharing
of its purpose, at once in a key generation and after one dealing in a resharing. An echo may
leave, and a mark counts, at any time after their writes, and a dealing may pass any step of the
number. The claim on progress takes approvals as given, and uses none of the rest.

**Left out.** Secrets and secrecy; the writing of the hash into a record, so keys that two
descriptions list; cut or failed writes; records that can be read again; the second write at a
start; disk space (the move remove stands for the word wiped); added parts; the refusals on a
failing file; restored disks; helpers; a dealer's
key; the test on the source's own file; bars and the log. Committees, purposes and
order are fixed data on which all hosts agree. Control of a host is played as control of each of
its places, and its release as the loss of its disk. A host with no live place is controlled by a
control on an unborn slot of it, also outside the membership, and a slot that was controlled stays so.
-/

namespace Reshare.KeyFiles

/-- The public data. -/
structure Setup (K P N X : Type) where
  /-- the hosts of each committee -/
  member : K → Finset P
  /-- the number in the description -/
  number : K → ℕ
  /-- the number of places that signing and dealing need -/
  T : K → ℕ
  /-- the number of exposed places that unforgeability bears -/
  f : K → ℕ
  /-- none for a committee that generates a key, else the key that moves to it -/
  purpose : K → Option X
  /-- the committee that a sharing is made for -/
  home : N → K
  /-- the public key of a sharing -/
  key : N → X
  /-- the committees of keys that the adversary made or has broken; no bound and no claim covers them -/
  outside : K → Bool

/-- Parts of the rule that a control may take out. -/
structure Rule where
  /-- step 4: only a marked place approves the report -/
  marks : Bool
  /-- step 1: a place for a move is born only at a host that holds a file of the key -/
  first : Bool
  /-- step 1: and only above that file -/
  floor : Bool
  /-- step 5: giving up refuses a stored place -/
  guard : Bool
  /-- step 7: the record goes last -/
  last : Bool
  /-- a start repeats step 6 -/
  repeats : Bool

/-- The whole rule. -/
def full : Rule := ⟨true, true, true, true, true, true⟩

/-- The state word of a record, with three states in which there is none. -/
inductive Word
  | unborn | «open» | stored | closed | gone
  /-- the adversary controls the place -/
  | broken
  deriving DecidableEq

/-- One place. -/
structure Place (N X : Type) where
  word : Word := .unborn
  /-- the key that the record names -/
  key : Option X := none
  /-- the sharing that the place has stored (kept as a note once the record is gone) -/
  name : Option N := none
  mark : Bool := false
  /-- the secrets of the place are on disk -/
  secrets : Bool := false
  /-- the share is on disk, readable or not -/
  share : Bool := false
  /-- some run, batch or approval of the place, of any key, is in memory -/
  memory : Bool := false
  /-- in the host's memory: step 6 has found the record and not yet closed it -/
  listed : Bool := false
  /-- word, key or number of the record cannot be read -/
  garbled : Bool := false
  /-- read or controlled during its life, or listed with keys that it did not draw -/
  exposed : Bool := false
  /-- controlled, damaged, destroyed, lost with its share, or read before its committee had a file -/
  faulty : Bool := false

/-- The state of all hosts. -/
structure State (K P N X : Type) where
  place : K → P → Place N X
  /-- an echo on this sharing has been sent in the name of this host -/
  sent : N → P → Bool
  /-- the old committee has dealt this sharing -/
  dealt : N → Bool
  /-- the key file of this sharing exists -/
  file : N → Bool
  /-- some sharing of this committee has a key file -/
  filed : K → Bool
  /-- on disk: the committee of the highest file of each key that the host has taken -/
  held : P → X → Option K
  /-- a note: the files that the host has taken since it last lost its disk or its file of that key -/
  seen : P → N → Bool
  /-- a note: the files that the host has ever taken -/
  took : P → N → Bool
  /-- the operators keep this file at hand -/
  published : N → Bool
  /-- on disk: the note that refuses each later birth -/
  retired : P → Bool

/-- The moves that the adversary may schedule. -/
inductive Action (K P N : Type)
  | birth (k : K) (p : P)
  | begin (k : K) (p : P)
  /-- a move from the sharing old to the sharing r -/
  | deal (r old : N)
  | store (r : N) (p : P)
  | echo (r : N) (p : P)
  | mark (r : N) (p : P)
  | certify (r : N)
  | giveUp (k : K) (p : P)
  | take (r : N) (p : P)
  | close (k : K) (p : P)
  | endRuns (k : K) (p : P)
  | wipeSecrets (k : K) (p : P)
  | wipeShare (k : K) (p : P)
  | remove (k : K) (p : P)
  /-- an operator closes a record by step 8, or one that cannot be read -/
  | destroy (k : K) (p : P)
  /-- memory is lost, and the host starts again -/
  | crash (p : P)
  /-- the disk is destroyed and memory is lost, so nothing is left of a record that stood; a disk that is only lost counts as live -/
  | lose (p : P)
  /-- the host is retired by step 8, and a record that still stands is lost as in lose -/
  | retire (p : P)
  /-- the held file of the key of r can no longer be read -/
  | loseFile (r : N) (p : P)
  | garble (k : K) (p : P)
  | publish (r : N)
  | damage (k : K) (p : P)
  /-- after removal only as the theft of a lasting key, which counts until the committee has a file -/
  | read (k : K) (p : P)
  | control (k : K) (p : P)
  /-- an echo in the name of an exposed place -/
  | falseEcho (r : N) (p : P)
  /-- a false file, for a key outside the claims or from the exposed places of a sharing that was sent -/
  | forge (r other : N)

variable {K P N X : Type} [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]

/-- Change one entry of a table. -/
def set {A B α : Type} [DecidableEq A] [DecidableEq B] (t : A → B → α) (a : A) (b : B) (v : α) :
    A → B → α :=
  fun a' b' => if a' = a ∧ b' = b then v else t a' b'

/-- Change one place. -/
def State.put (st : State K P N X) (k : K) (p : P) (v : Place N X) : State K P N X :=
  { st with place := set st.place k p v }

/-- Change all places of one host. -/
def State.each (st : State K P N X) (p : P) (g : K → Place N X → Place N X) : State K P N X :=
  { st with place := fun k q => if q = p then g k (st.place k q) else st.place k q }

/-- Record a key file. -/
def State.fire (s : Setup K P N X) (st : State K P N X) (r : N) : State K P N X :=
  { st with file := fun r' => decide (r' = r) || st.file r'
            filed := fun k => decide (k = s.home r) || st.filed k }

/-- The higher of a held file and a new one. -/
def raise : Option K → K → Option K
  | none, k => some k
  | some h, k => if h < k then some k else some h

/-- The record stands. -/
def Place.stands (c : Place N X) : Bool := c.word = .open || c.word = .stored || c.word = .closed

/-- The record is open or stored, and can be read. -/
def Place.serves (c : Place N X) : Bool := (c.word = .open || c.word = .stored) && !c.garbled

/-- The record has this word, and can be read. -/
def Place.Reads (c : Place N X) (w : Word) : Prop := c.word = w ∧ c.garbled = false

instance (c : Place N X) (w : Word) : Decidable (c.Reads w) := by unfold Place.Reads; infer_instance

/-- Something is left that a reader could use. -/
def Place.material (c : Place N X) : Bool := c.secrets || c.share || c.memory

/-- Step 6 finds this record: it names a key of which the host holds a higher file. -/
def due (held : X → Option K) (k : K) (c : Place N X) : Bool :=
  c.serves && match c.key.bind held with
    | some h => decide (k < h)
    | none => false

/-- The test of step 1. -/
def mayBeBorn (s : Setup K P N X) (u : Rule) (held : X → Option K) (k : K) : Bool :=
  match s.purpose k with
  | none => true
  | some x => match held x with
    | none => !u.first
    | some h => !u.floor || decide (s.number h < s.number k)

/-- The sharing is of the purpose of its committee. -/
def Fits (s : Setup K P N X) (r : N) : Prop :=
  s.purpose (s.home r) = none ∨ s.purpose (s.home r) = some (s.key r)

instance (s : Setup K P N X) (r : N) : Decidable (Fits s r) := by unfold Fits; infer_instance

/-- The exposed places of a committee. -/
def exposed (s : Setup K P N X) (st : State K P N X) (k : K) : Finset P :=
  (s.member k).filter fun p => (st.place k p).exposed = true

/-- The faulty places of a committee. -/
def faulty (s : Setup K P N X) (st : State K P N X) (k : K) : Finset P :=
  (s.member k).filter fun p => (st.place k p).faulty = true

/-- The values of this sharing have been sent. -/
def Sent (s : Setup K P N X) (st : State K P N X) (r : N) : Prop :=
  s.purpose (s.home r) = none ∨ st.dealt r = true

instance (s : Setup K P N X) (st : State K P N X) (r : N) : Decidable (Sent s st r) := by
  unfold Sent; infer_instance

/-- The unexposed places that can approve the report on a sharing. -/
def signers (s : Setup K P N X) (u : Rule) (st : State K P N X) (r : N) : Finset P :=
  (s.member (s.home r)).filter fun p => (st.place (s.home r) p).exposed = false ∧
    (st.place (s.home r) p).name = some r ∧ (u.marks = true → (st.place (s.home r) p).mark = true)

/-- The unexposed places that can deal from a sharing, with or without mark and file. -/
def dealers (s : Setup K P N X) (st : State K P N X) (r : N) : Finset P :=
  (s.member (s.home r)).filter fun p => (st.place (s.home r) p).exposed = false ∧
    (st.place (s.home r) p).name = some r ∧
    ((st.place (s.home r) p).memory = true ∨ (st.place (s.home r) p).Reads .stored)

/-- A host loses its records, files and memory. A place whose word is stored becomes faulty. -/
def State.wipe (st : State K P N X) (p : P) : State K P N X :=
  { st.each p fun _ c =>
      if c.stands = true then
        { c with word := .gone, key := none, secrets := false, share := false, memory := false,
                 listed := false, garbled := false, faulty := c.faulty || c.word = .stored }
      else c with
    held := fun q x => if q = p then none else st.held q x
    seen := fun q r => if q = p then false else st.seen q r }

/-- One move, or none if its test fails. -/
def step (s : Setup K P N X) (u : Rule) (st : State K P N X) :
    Action K P N → Option (State K P N X)
  | .birth k p =>
    if p ∈ s.member k ∧ (st.place k p).word = .unborn ∧ mayBeBorn s u (st.held p) k = true ∧
        st.retired p = false then
      some (st.put k p { st.place k p with word := .open, key := s.purpose k, secrets := true })
    else none
  | .begin k p =>
    if (st.place k p).serves = true then some (st.put k p { st.place k p with memory := true })
    else none
  | .deal r old =>
    if s.key old = s.key r ∧ s.number (s.home old) < s.number (s.home r) ∧
        0 < (dealers s st old).card then
      some { st with dealt := fun r' => decide (r' = r) || st.dealt r' }
    else none
  | .store r p =>
    if (st.place (s.home r) p).Reads .open ∧ Fits s r ∧ Sent s st r then
      some (st.put (s.home r) p { st.place (s.home r) p with
        word := .stored, key := some (s.key r), name := some r, share := true })
    else none
  | .echo r p =>
    if (st.place (s.home r) p).name = some r then some { st with sent := set st.sent r p true }
    else none
  | .mark r p =>
    if (st.place (s.home r) p).Reads .stored ∧ (st.place (s.home r) p).name = some r ∧
        ∀ q ∈ s.member (s.home r), q ≠ p → st.sent r q = true then
      some (st.put (s.home r) p { st.place (s.home r) p with mark := true })
    else none
  | .certify r => if 0 < (signers s u st r).card then some (st.fire s r) else none
  | .giveUp k p =>
    if (st.place k p).Reads .open ∨ (u.guard = false ∧ (st.place k p).Reads .stored) then
      some (st.put k p { st.place k p with word := .closed })
    else none
  | .take r p =>
    if st.file r = true then
      let held := set st.held p (s.key r) (raise (st.held p (s.key r)) (s.home r))
      some { st.each p fun k c => { c with listed := c.listed || due (held p) k c } with
        held := held, seen := set st.seen p r true, took := set st.took p r true }
    else none
  | .close k p =>
    if (st.place k p).listed = true ∧ due (st.held p) k (st.place k p) = true then
      some (st.put k p { st.place k p with word := .closed, listed := false })
    else none
  | .endRuns k p =>
    if (st.place k p).Reads .closed then some (st.put k p { st.place k p with memory := false })
    else none
  | .wipeSecrets k p =>
    if (st.place k p).Reads .closed then some (st.put k p { st.place k p with secrets := false })
    else none
  | .wipeShare k p =>
    if (st.place k p).Reads .closed then some (st.put k p { st.place k p with share := false })
    else none
  | .remove k p =>
    if (st.place k p).Reads .closed ∧ (u.last = true → (st.place k p).material = false) then
      some (st.put k p { st.place k p with word := .gone, key := none, listed := false })
    else none
  | .destroy k p =>
    if (st.place k p).stands = true then
      some (st.put k p { st.place k p with word := .closed, garbled := false, faulty := true })
    else none
  | .crash p =>
    some (st.each p fun k c =>
      { c with memory := false, listed := u.repeats && due (st.held p) k c })
  | .lose p => some (st.wipe p)
  | .retire p => some { st.wipe p with retired := fun q => decide (q = p) || st.retired q }
  | .loseFile r p =>
    let held := set st.held p (s.key r) none
    some { st.each p fun k c => { c with listed := c.listed && due (held p) k c } with
      held := held, seen := fun q r' => if q = p ∧ s.key r' = s.key r then false else st.seen q r' }
  | .garble k p =>
    if (st.place k p).stands = true then
      some (st.put k p { st.place k p with garbled := true, faulty := true })
    else none
  | .publish r =>
    if st.file r = true then
      some { st with published := fun r' => decide (r' = r) || st.published r' }
    else none
  | .damage k p => some (st.put k p { st.place k p with faulty := true })
  | .read k p =>
    if (st.place k p).word ≠ .gone ∨ st.filed k = false then
      some (st.put k p { st.place k p with
        exposed := true, faulty := (st.place k p).faulty || !st.filed k })
    else none
  | .control k p =>
    if (st.place k p).word ≠ .gone then
      some (st.put k p { st.place k p with word := .broken, exposed := true, faulty := true })
    else none
  | .falseEcho r p =>
    if (st.place (s.home r) p).exposed = true then some { st with sent := set st.sent r p true }
    else none
  | .forge r other =>
    if s.outside (s.home r) = true ∨ (s.outside (s.home other) = false ∧ Sent s st other ∧
        s.f (s.home other) < (exposed s st (s.home other)).card)
    then some (st.fire s r) else none

/-- A sequence of moves. -/
def run (s : Setup K P N X) (u : Rule) :
    State K P N X → List (Action K P N) → Option (State K P N X)
  | st, [] => some st
  | st, a :: as => (step s u st a).bind fun st' => run s u st' as

/-- At the start there is no place, no key and no file, so key generation is the first move. -/
def start : State K P N X where
  place _ _ := {}
  sent _ _ := false
  dealt _ := false
  file _ := false
  filed _ := false
  held _ _ := none
  seen _ _ := false
  took _ _ := false
  published _ := false
  retired _ := false

/-- All committees of one key lie on one side, inside the claims or outside. -/
def Apart (s : Setup K P N X) : Prop :=
  (∀ r r', s.key r = s.key r' → s.outside (s.home r) = s.outside (s.home r')) ∧
    ∀ k r, s.purpose k = some (s.key r) → s.outside k = s.outside (s.home r)

/-- The order compares numbers first. -/
def Numbered (s : Setup K P N X) : Prop := ∀ k k', s.number k < s.number k' → k < k'

/-- The state follows from moves under the whole rule. Each committee inside the claims that
generates a key, or to which an unexposed place has dealt, has at most f exposed places. Other
descriptions that name the key have no bound. -/
def Reached (s : Setup K P N X) (st : State K P N X) : Prop :=
  Apart s ∧ Numbered s ∧ (∃ moves, run s full start moves = some st) ∧
    ∀ r, s.outside (s.home r) = false → Sent s st r →
      (exposed s st (s.home r)).card ≤ s.f (s.home r)

/-- Inside the claims, two runs of key generation give two keys. -/
def Fresh (s : Setup K P N X) : Prop :=
  ∀ r r', s.outside (s.home r) = false → s.purpose (s.home r) = none →
    s.purpose (s.home r') = none → s.key r = s.key r' → r = r'

/-- The place has the share and its secrets in a record that reads, and no held file is above it. -/
def Keeps (s : Setup K P N X) (st : State K P N X) (r : N) (p : P) : Prop :=
  let c := st.place (s.home r) p
  c.Reads .stored ∧ c.name = some r ∧ c.share = true ∧ c.secrets = true ∧
    due (st.held p) (s.home r) c = false

instance (s : Setup K P N X) (st : State K P N X) (r : N) (p : P) : Decidable (Keeps s st r p) := by
  unfold Keeps; infer_instance

/-- The places that are not faulty and keep the sharing. -/
def holders (s : Setup K P N X) (st : State K P N X) (r : N) : Finset P :=
  (s.member (s.home r)).filter fun p => (st.place (s.home r) p).faulty = false ∧ Keeps s st r p

/-- The host has ever taken a file of the same key and of higher order; a take before a loss of its disk or of its file of this key counts too. -/
def Passed (s : Setup K P N X) (st : State K P N X) (r : N) (p : P) : Prop :=
  ∃ r', st.took p r' = true ∧ s.key r' = s.key r ∧ s.home r < s.home r'

/-- The sharing has a file, and no file of its key has a higher order. -/
def Newest (s : Setup K P N X) (st : State K P N X) (r : N) : Prop :=
  st.file r = true ∧ ∀ r', st.file r' = true → s.key r' = s.key r → s.home r' ≤ s.home r

/-- The committee receives the key, or one of its runs generates it. -/
def Serves (s : Setup K P N X) (k : K) (x : X) : Prop :=
  s.purpose k = some x ∨ (s.purpose k = none ∧ ∃ r, s.home r = k ∧ s.key r = x)

/-- The place is exposed, or nothing is left of it. -/
def Place.Empty (c : Place N X) : Prop := c.exposed = true ∨ c.material = false

/-- The place is empty, or on the list of step 6 (it may still be whole, and serve), or closed, or
its record cannot be read. -/
def Place.Leaving (c : Place N X) : Prop :=
  c.Empty ∨ (c.listed = true ∧ c.serves = true) ∨ c.word = .closed ∨ c.garbled = true

/-- The host has no record that step 6 would close, no closed one, and none that cannot be read. -/
def Idle (s : Setup K P N X) (st : State K P N X) (p : P) : Prop :=
  ∀ k, p ∈ s.member k → due (st.held p) k (st.place k p) = false ∧
    (st.place k p).word ≠ .closed ∧ (st.place k p).garbled = false

/-- The place is leaving, and empty if its host is idle. -/
def Goes (s : Setup K P N X) (st : State K P N X) (k : K) (p : P) : Prop :=
  (st.place k p).Leaving ∧ (Idle s st p → (st.place k p).Empty)

/-- **No loss.** Each place of a sharing with a key file is faulty, or keeps the share with its
secrets, or its host has ever taken a higher file. So T places keep a sharing that no host of its
committee has passed, if at most N - T are faulty. The key has a newest sharing, and no host has
passed it. -/
def Whole : Prop :=
  ∀ (K P N X : Type) [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]
    (s : Setup K P N X) (st : State K P N X), Reached s st →
      ∀ r, s.outside (s.home r) = false → st.file r = true →
      (∀ p ∈ s.member (s.home r),
        (st.place (s.home r) p).faulty = true ∨ Keeps s st r p ∨ Passed s st r p) ∧
      ((∀ p ∈ s.member (s.home r), ¬ Passed s st r p) →
        (faulty s st (s.home r)).card + s.T (s.home r) ≤ (s.member (s.home r)).card →
        s.T (s.home r) ≤ (holders s st r).card) ∧
      ∃ t, s.key t = s.key r ∧ Newest s st t ∧ ∀ p, ¬ Passed s st t p

/-- **Old material goes.** At a host that has taken a file, and has since lost neither its disk nor
its file of this key, each place in a lower committee that serves the key is leaving. While the host
is idle, nothing is left of such a place unless it is exposed. -/
def Gone : Prop :=
  ∀ (K P N X : Type) [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]
    (s : Setup K P N X) (st : State K P N X), Fresh s → Reached s st →
      ∀ r p k, s.outside k = false → st.seen p r = true → k < s.home r → Serves s k (s.key r) →
        p ∈ s.member k → Goes s st k p

/-- **One name.** A committee gets a key file on one sharing at most, so on one key. -/
def OneName : Prop :=
  ∀ (K P N X : Type) [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]
    (s : Setup K P N X) (st : State K P N X), Reached s st →
      ∀ r r', s.outside (s.home r) = false → st.file r = true → st.file r' = true →
        s.home r = s.home r' → r = r'

/-- **One line.** Two sharings of one key with files lie in two committees, and the lower one goes
at each host that has taken the file of the higher one. -/
def OneLine : Prop :=
  ∀ (K P N X : Type) [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]
    (s : Setup K P N X) (st : State K P N X), Fresh s → Reached s st →
      ∀ r r', s.outside (s.home r) = false → st.file r = true → st.file r' = true →
        s.key r = s.key r' → r ≠ r' → s.home r ≠ s.home r' ∧
        (s.home r < s.home r' → ∀ p ∈ s.member (s.home r), st.seen p r' = true →
          Goes s st (s.home r) p)

/-- **Erasing can end.** A host can finish with a listed or closed record that reads, by its own
steps and with no message, and then neither record nor material is left. -/
def Finishes : Prop :=
  ∀ (K P N X : Type) [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]
    (s : Setup K P N X) (st : State K P N X), Reached s st →
      ∀ k p, s.outside k = false → ((st.place k p).listed = true ∧ (st.place k p).serves = true) ∨
        (st.place k p).Reads .closed →
      ∃ st', run s full st
          ((if (st.place k p).word = .closed then [] else [.close k p]) ++
            [.endRuns k p, .wipeSecrets k p, .wipeShare k p, .remove k p]) = some st' ∧
        (st'.place k p).word = .gone ∧ (st'.place k p).material = false

/-- The operators keep the file, or a host holds it on which no slot was ever controlled. A host
with no live place counts as controlled only after a control on one of its slots. -/
def AtHand (s : Setup K P N X) (st : State K P N X) (r : N) : Prop :=
  st.published r = true ∨ ∃ q, st.seen q r = true ∧ st.held q (s.key r) = some (s.home r) ∧
    ∀ k, (st.place k q).word ≠ .broken

/-- A move that needs no help from the adversary or from a faulty place. A file is at hand, T
holders deal to places that are all open, echoes are true, and T marked holders sign. -/
def Honest (s : Setup K P N X) (st : State K P N X) : Action K P N → Prop
  | .take r _ => AtHand s st r
  | .birth .. | .store .. => True
  | .deal r old => s.T (s.home old) ≤ (holders s st old).card ∧
      s.number (s.home r) < s.number (s.home old) + 2 ^ 32 ∧
      ∀ q ∈ s.member (s.home r), (st.place (s.home r) q).Reads .open
  | .echo r p => p ∈ holders s st r
  | .mark r _ => s.member (s.home r) ⊆ holders s st r
  | .certify r => s.T (s.home r) ≤
      ((holders s st r).filter fun p => (st.place (s.home r) p).mark = true).card
  | _ => False

/-- Honest moves lead from one state to another. -/
inductive Leads (s : Setup K P N X) : State K P N X → State K P N X → Prop
  | done (st : State K P N X) : Leads s st st
  | move {st mid st' : State K P N X} (a : Action K P N) : Honest s st a →
      step s full st a = some mid → Leads s mid st' → Leads s st st'

/-- **No freeze.** Let T places that are not faulty keep a sharing with a file, with T above f, and
let a file of its key, of no higher order, be at hand. Let a new committee for this key have a
number above those of this sharing (by less than 2^32) and of all files of the key, at least T hosts
and no retired one, no place that is born, exposed or faulty, and no dealing yet. (The machine lets
the network deal to unborn places, which the start of a move in a design excludes.) Then honest moves
lead to a key file of the new committee. No move of the adversary falls among them, so a withheld file that closes a dealer
during the move is left out, and so is a retry on places that are already open. -/
def Progress : Prop :=
  ∀ (K P N X : Type) [LinearOrder K] [DecidableEq P] [DecidableEq N] [DecidableEq X]
    (s : Setup K P N X) (st : State K P N X), Reached s st → ∀ old new shown,
      s.outside (s.home old) = false → st.file old = true → st.dealt new = false →
      s.f (s.home old) < s.T (s.home old) →
      s.T (s.home old) ≤ (holders s st old).card →
      AtHand s st shown → s.key shown = s.key old → s.home shown ≤ s.home old →
      s.key new = s.key old → s.purpose (s.home new) = some (s.key old) →
      s.number (s.home old) < s.number (s.home new) →
      s.number (s.home new) < s.number (s.home old) + 2 ^ 32 →
      (∀ r, st.file r = true → s.key r = s.key old → s.number (s.home r) < s.number (s.home new)) →
      (∀ p ∈ s.member (s.home new), st.retired p = false ∧
        (st.place (s.home new) p).word = .unborn ∧ (st.place (s.home new) p).exposed = false ∧
        (st.place (s.home new) p).faulty = false) →
      0 < s.T (s.home new) → s.T (s.home new) ≤ (s.member (s.home new)).card →
      ∃ st', Leads s st st' ∧ st'.file new = true

end Reshare.KeyFiles
