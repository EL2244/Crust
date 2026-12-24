import Refine.ChainRelay.Spec.Wire
/-!
# The relay's settings and state

Times are nanoseconds. Counters stop at 2^64 - 1, and times at the greatest span that Rust's Duration holds.
-/
namespace Refine.ChainRelay.Spec

def top : ℕ := 2 ^ 64 - 1
/-- The sum of two counters. -/
def plus (a b : ℕ) : ℕ := min (a + b) top
/-- The time d after t. -/
def after (t d : ℕ) : ℕ := min (t + d) (2 ^ 64 * 10 ^ 9 - 1)
/-- Two milliseconds: the lateness that the pace forgives, and the pause before a replay. -/
def slack : ℕ := 2 * 10 ^ 6

structure Settings where
  grace : ℕ
  hold : ℕ
  timeout : ℕ
  keep : ℕ
  keepLeast : ℕ
  keepMost : ℕ
  share : Option ℕ
  rate : Option ℕ
  votes : ℕ
  announced : ℕ
  waiting : ℕ
  replay : Bool

/-- What stays fixed for one relay: n validators, digests of size bytes, block digests of payload bytes. -/
structure Conf extends Settings where
  layout : Layout
  hash : Bytes → Bytes
  size : ℕ
  epoch : ℕ
  n : ℕ
  me : Option ℕ
  payload : ℕ
  seed : Bytes

def Conf.faults (C : Conf) : ℕ := (C.n - 1) / 3
def Conf.partDigest (C : Conf) (p : Bytes) : Bytes := C.hash (ascii "certificate-relay/part" ++ p)
/-- The string whose hash names a certificate, from the digests of its parts. -/
def listInput (subject frame : Bytes) (digests : List Bytes) : Bytes :=
  ascii "certificate-relay/list" ++ subject ++ be 8 frame.length ++ frame ++ digests.flatten
def Conf.print (C : Conf) (salt digest : Bytes) : Bytes :=
  (C.hash (ascii "certificate-relay/fingerprint" ++ salt ++ digest)).take 8

inductive Action
  | broadcast (m : Bytes)
  | send (peer : ℕ) (m : Bytes)
  | deliver (peer : ℕ) (m : Bytes)
  | replay (peer : ℕ) (m : Bytes)
  deriving DecidableEq

structure Counts where
  announced : ℕ := 0
  whole : ℕ := 0
  asked : ℕ := 0
  filled : ℕ := 0
  filledBytes : ℕ := 0
  refused : ℕ := 0
  rebuilt : ℕ := 0
  pulled : ℕ := 0
  replayed : ℕ := 0
  malformed : ℕ := 0

/-- A certificate of the own engine. -/
structure Kept where
  slot : Slot
  digest : Bytes
  message : Bytes
  /-- The parts end to end, the length of one, and their digests. -/
  parts : Bytes
  part : ℕ
  digests : List Bytes
  /-- The bytes of the message and of any second copy of its body. -/
  held : ℕ
  announce : Bytes
  /-- The times of the first and of the last announcement, and the peers whose ask was taken since the last. -/
  first : ℕ
  last : ℕ
  taken : List ℕ
  repeated : Bool
  /-- The validators that are counted as announcers of the slot (rules 1 and 3). -/
  heard : List ℕ

/-- An ask that waits for its answer. -/
structure Waiting where
  peer : ℕ
  slot : Slot
  digest : Bytes
  missing : List Bool
  ready : ℕ
  toss : ℕ

/-- A validator's announcement of a slot that the engine lacks. -/
structure Offer where
  peer : ℕ
  subject : Bytes
  frame : Bytes
  digest : Bytes
  shape : Shape
  fresh : Bool := true
  /-- An ask is unanswered since this time, and a round waits for it while it is running. -/
  opened : Option ℕ := none
  running : Bool := false
  /-- The hash of the certificate that its answer completed. -/
  answer : Option Bytes := none

/-- A slot that the engine lacks, with its search. -/
structure Want where
  slot : Slot
  offers : List Offer := []
  due : Option ℕ := none
  reach : ℕ := 0
  asked : List ℕ := []
  began : ℕ := 0
  /-- It waits for a finalization whose search has this reach. -/
  parked : Option ℕ := none
  /-- The senders for which it waits by rule 9, each with its deadline, and all for which it has ever waited. -/
  given : List (ℕ × ℕ) := []
  gave : List ℕ := []

structure Vote where
  slot : Slot
  message : Bytes
  subject : Bytes
  part : Bytes
  digest : Bytes
  early : Bool
  pinned : ℕ

structure Peer where
  blocked : Bool := false
  votes : List Vote := []
  announced : List Slot := []
  /-- The mark of rule 5, in steps of the counter, or zero. -/
  failed : ℕ := 0
  /-- Its announcements since it was last asked, and when that was, in steps of the counter. -/
  since : ℕ := top
  asked : ℕ := 0
  /-- The step at which each half of a turn last asked it, or zero, and the time before which it is not shown. -/
  turned : ℕ × ℕ := (0, 0)
  heard : ℕ := 0
  /-- The first cycle in which it may be answered again. -/
  cycle : ℕ := 0
  /-- Its credit when the total earned stood at mark. -/
  credit : ℕ := top
  mark : ℕ := 0

structure State where
  finalized : Option ℕ := none
  held : List Slot := []
  reached : ℕ := 0
  owed : ℕ := 0
  replay : Option ℕ := none
  /-- In the order of their last announcements. -/
  kept : List Kept := []
  waiting : List Waiting := []
  earned : ℕ := 0
  freeAt : ℕ := 0
  cycle : ℕ := 0
  outer : ℕ := 0
  wants : List Want := []
  peers : List Peer
  step : ℕ := 0
  /-- When the next turn of rule 11 is due, and the goals that each half of the last one noted for validators. -/
  turn : Option ℕ := none
  goals : List (ℕ × Slot) × List (ℕ × Slot) := ([], [])
  actions : List Action := []
  counts : Counts := {}

def start (C : Conf) : State := { peers := List.replicate C.n {} }

/-! ## Small steps -/

/-- A set of peers with one more. -/
def add (l : List ℕ) (p : ℕ) : List ℕ := if p ∈ l then l else l ++ [p]
/-- The item goes before the first one that it precedes. -/
def insertBy {α : Type} (before : α → α → Bool) (x : α) (l : List α) : List α :=
  l.insertIdx (l.findIdx (before x)) x
def addSlot (l : List Slot) (x : Slot) : List Slot := if x ∈ l then l else insertBy Slot.below x l
/-- The first of the least items. -/
def least {α : Type} (before : α → α → Bool) (l : List α) : Option α :=
  l.foldl (fun best x => match best with
    | some y => if before x y then some x else some y
    | none => some x) none
/-- A number of parts, cut to all parts, in units of 1/1,024 of all parts, rounded up. -/
def cost (count parts : ℕ) : ℕ := (min count parts * 1024 + parts - 1) / parts

namespace State
variable (s : State)
def peer (p : ℕ) : Peer := s.peers.getD p {}
def onPeer (p : ℕ) (f : Peer → Peer) : State := { s with peers := s.peers.modify p f }
def want (w : ℕ) : Want := s.wants.getD w { slot := ⟨0, .notarize⟩ }
def onWant (w : ℕ) (f : Want → Want) : State := { s with wants := s.wants.modify w f }
def emit (a : Action) : State := { s with actions := s.actions ++ [a] }
def count (f : Counts → Counts) : State := { s with counts := f s.counts }
/-- A peer that was not yet met gets a fresh state. -/
def admit (p : ℕ) : State := { s with peers := s.peers ++ List.replicate (p + 1 - s.peers.length) {} }
def mark (p step : ℕ) : State := s.onPeer p fun x => { x with failed := step }
def holds (slot : Slot) : Bool := slot.view ≤ s.finalized.getD 0 ∨ slot ∈ s.held
/-- The place of a slot among the wanted. -/
def wanted (slot : Slot) : Option ℕ := s.wants.findIdx? (·.slot = slot)
end State

def Want.onOffer (x : Want) (k : ℕ) (f : Offer → Offer) : Want := { x with offers := x.offers.modify k f }
def Peer.onVote (x : Peer) (k : ℕ) (f : Vote → Vote) : Peer := { x with votes := x.votes.modify k f }
/-- The place of its vote on a subject. -/
def Peer.voted (x : Peer) (subject : Bytes) : Option ℕ := x.votes.findIdx? (·.subject = subject)
/-- The length by which credit is counted. -/
def Kept.length (k : Kept) : ℕ := max k.message.length k.parts.length

/-- The counter steps on. -/
def State.stepped (s : State) : State := { s with step := plus s.step 1 }
/-- The salt and the toss of the step at which the counter stands. -/
def draw (C : Conf) (s : State) : Bytes × ℕ :=
  let d := C.hash (ascii "certificate-relay/draw" ++ C.seed ++ be 8 s.step)
  (d.take 16, number ((d.drop 16).take 8))

def refuse (s : State) (p : ℕ) (digest : Bytes) : State :=
  (s.emit (.send p (Message.refuse digest).encode)).count fun c => { c with refused := plus c.refused 1 }

/-- The cycle of validators ends if no ask of theirs is due. -/
def drained (C : Conf) (s : State) (now : ℕ) : State :=
  if s.waiting.any fun x => x.ready ≤ now ∧ x.peer < C.n then s else { s with cycle := plus s.cycle 1 }

end Refine.ChainRelay.Spec
