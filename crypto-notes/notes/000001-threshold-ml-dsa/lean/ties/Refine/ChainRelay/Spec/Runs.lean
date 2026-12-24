import Refine.ChainRelay.Spec.Rounds
/-!
# The invariant, runs, and what section 5 of specs/certificate-relay.md claims of them
-/
namespace Refine.ChainRelay.Spec
variable (C : Conf)

/-- The sizes for which the claims are made. -/
structure Conf.Fits : Prop where
  n : 1 ≤ C.n ∧ C.n ≤ 2 ^ 16
  size : 32 ≤ C.size ∧ C.size ≤ 2 ^ 16
  hash : ∀ x, (C.hash x).length = C.size
  layout : C.layout.Sane
  room : C.keepMost ≤ 2 ^ 16 ∧ C.votes ≤ 2 ^ 16 ∧ C.announced ≤ 2 ^ 16 ∧ C.waiting ≤ 2 ^ 16

/-! ## The invariant -/

def Offer.Ok (o : Offer) : Prop :=
  o.peer < C.n ∧ o.shape.Fits o.frame ∧ o.subject.length < 2 ^ 32 ∧ o.frame.length < 2 ^ 32 ∧ o.digest.length = C.size
def Want.Ok (x : Want) : Prop :=
  (∀ o ∈ x.offers, o.Ok C) ∧ (x.offers.map (·.peer)).Nodup ∧ x.asked.Nodup ∧ x.gave.Nodup ∧ (∀ p ∈ x.gave, p < C.n) ∧
    (∀ g ∈ x.given, g.1 < C.n) ∧ x.given.length ≤ x.gave.length
def Kept.Ok (k : Kept) : Prop :=
  k.parts.length = k.digests.length * k.part ∧ k.message.length < 2 ^ 32 ∧ k.parts.length ≤ 2 ^ 40 ∧
    k.digests.length ≤ 2 ^ 17 ∧ k.digest.length = C.size ∧ k.taken.Nodup ∧ k.heard.Nodup ∧ ∀ p ∈ k.heard, p < C.n
def Vote.Ok (v : Vote) : Prop := v.digest = C.partDigest v.part ∧ v.part.length < 2 ^ 32 ∧ v.message.length < 2 ^ 32

/-- The parts of the state fit one another. -/
structure Ok (s : State) : Prop where
  peers : C.n ≤ s.peers.length ∧ s.peers.length ≤ 2 ^ 32
  wants : ∀ x ∈ s.wants, x.Ok C
  kept : ∀ k ∈ s.kept, k.Ok C
  waiting : ∀ x ∈ s.waiting, x.peer < s.peers.length ∧ x.missing.length ≤ 2 ^ 17 ∧ x.digest.length = C.size
  votes : ∀ y ∈ s.peers, ∀ v ∈ y.votes, v.Ok C
  marks : ∀ y ∈ s.peers, y.mark ≤ s.earned
  earned : s.earned ≤ top

/-- **The store.** The lists below, but for the wants, are bounded in length, and the held, announced and wanted slots are in order. -/
structure Bounded (s : State) : Prop where
  kept : s.kept.length ≤ C.keepMost ∧ (s.kept.map (·.slot)).Nodup ∧ (s.kept.map (·.digest)).Nodup
  held : s.held.length ≤ 1024 ∧ s.held.Pairwise (·.below ·)
  votes : ∀ p, (s.peer p).votes.length ≤ if p < C.n then C.votes else 0
  announced : ∀ p, (s.peer p).announced.length ≤ (if p < C.n then 2 * C.announced else 0) ∧
    (s.peer p).announced.Pairwise (·.below ·)
  waiting : ∀ p, s.waiting.countP (·.peer = p) ≤ C.waiting
  wants : s.wants.Pairwise (·.slot.below ·.slot) ∧ ∀ x ∈ s.wants, x.offers ≠ []
  /-- A peer has an offer for just the slots that are listed as its announcements. -/
  offers : ∀ p slot, slot ∈ (s.peer p).announced ↔ ∃ x ∈ s.wants, x.slot = slot ∧ ∃ o ∈ x.offers, o.peer = p

def Inv (s : State) : Prop := Ok C s ∧ Bounded C s

/-! ## Runs -/

inductive Event
  | broadcast (now : ℕ) (m : Bytes)
  | vote (now peer : ℕ) (m : Bytes)
  | receive (now peer : ℕ) (m : Bytes)
  | block (now peer : ℕ) (blocked : Bool)
  | unplayed (now peer : ℕ) (m : Bytes)
  | tick (now : ℕ)
  | counts

/-- Messages are shorter than 2^32 bytes, and peers are numbered in 32 bits. -/
def Event.Small : Event → Prop
  | .broadcast _ m => m.length < 2 ^ 32
  | .vote _ p m | .receive _ p m | .unplayed _ p m => p < 2 ^ 32 ∧ m.length < 2 ^ 32
  | .block _ p _ => p < 2 ^ 32
  | _ => True

def step (s : State) : Event → State
  | .broadcast now m => (broadcast C s now m).2
  | .vote now p m => vote C s now p m
  | .receive now p m => receive C s now p m
  | .block now p b => block C s now p b
  | .unplayed now p m => unplayed s now p m
  | .tick now => tick C s now
  | .counts => { s with counts := {} }

/-- The caller takes the actions after each event. The result holds the state and all actions, oldest first. -/
def run (events : List Event) : State × List Action :=
  events.foldl (fun (s, out) e => ({ step C s e with actions := [] }, out ++ (step C s e).actions)) (start C, [])

/-- The state that event i meets. -/
def before (events : List Event) (i : ℕ) : State := (run C (events.take i)).1

/-- What rule 7 decided when it sent a Fill at the time now. -/
structure Bill where
  now : ℕ
  peer : ℕ
  slot : Slot
  digest : Bytes
  message : Bytes
  price : ℕ
  /-- The price times the bytes of the parts, and whether the credit covered it. -/
  amount : ℕ
  paid : Bool
  repeated : Bool
  cycle : ℕ

def bill (s : State) (now i : ℕ) : Option Bill :=
  let x := s.ask i
  ((keptFor s x).filter fun k => sends C s k x.peer (x.missing.count true) x.toss).map fun k =>
    ⟨now, x.peer, k.slot, x.digest, (Message.fill x.digest (k.fill x.missing)).encode, price C k x.peer,
      x.missing.count true * k.part * price C k x.peer, pays C s k x.peer (x.missing.count true), k.repeated,
      cycleOf C s x.peer⟩
/-- The bills of the first k turns of serve. -/
def billsFrom (now : ℕ) : ℕ → State → List Bill
  | 0, _ => []
  | k + 1, s => ((next C s now).bind (bill C s now)).toList ++ billsFrom now k (serveOne C s now)
def billsOf (s : State) : Event → List Bill
  | .tick now => billsFrom C now (search C s now).waiting.length (search C s now)
  | _ => []
def bills (events : List Event) : List Bill :=
  (List.range events.length).flatMap fun i => (events[i]?.map (billsOf C (before C events i))).getD []

/-- One turn of serve in the tick that is event number event: the state that it meets and the ask that it takes. -/
structure Turn where
  event : ℕ
  now : ℕ
  state : State
  place : ℕ
def Turn.ask (t : Turn) : Waiting := t.state.ask t.place
def Turn.bill (t : Turn) : Option Bill := Spec.bill C t.state t.now t.place
def turnsFrom (event now : ℕ) : ℕ → State → List Turn
  | 0, _ => []
  | k + 1, s => ((next C s now).map (⟨event, now, s, ·⟩)).toList ++ turnsFrom event now k (serveOne C s now)
def turnsAt (events : List Event) (i : ℕ) : List Turn :=
  match events[i]? with
  | some (.tick now) => let s := search C (before C events i) now; turnsFrom C i now s.waiting.length s
  | _ => []

/-- A message of the relay with this tag and digest. -/
def Tagged (tag : ℕ) (digest m : Bytes) : Bool := (byte tag :: digest).isPrefixOf m
def Action.announces (digest : Bytes) : Action → Bool
  | .broadcast m => Tagged 0x80 digest m
  | _ => false
def Action.sendsTo (p tag : ℕ) (digest : Bytes) : Action → Bool
  | .send q m => q = p ∧ Tagged tag digest m
  | _ => false
/-- The message of the relay that the event brings from p, if it is well formed. -/
def Event.brings (p : ℕ) : Event → Option Message
  | .receive _ q m => if q = p then Message.decode m C.size C.payload else none
  | _ => none
def Message.isAnnounce : Message → Bool
  | .announce .. => true
  | _ => false
def Message.isAsk : Message → Bool
  | .ask .. => true
  | _ => false
/-- The event brings from p an announcement of any epoch that names the slot. -/
def Event.names (p : ℕ) (slot : Slot) (e : Event) : Bool :=
  match e.brings C p with
  | some (.announce subject _ _) => (readSubject subject C.payload).any (·.slot = slot)
  | _ => false

/-- The event brings to the state s an announcement of the slot that rule 3 counts: it is of the epoch, its frame has
a shape, and q is not blocked and not the relay's own validator. -/
def Event.counted (s : State) (q : ℕ) (slot : Slot) (e : Event) : Bool :=
  match e.brings C q with
  | some (.announce subject frame _) => (readSubject subject C.payload).any (fun x => x.epoch = C.epoch ∧ x.slot = slot) ∧
      (C.layout.shape frame).isSome ∧ ¬(s.peer q).blocked ∧ C.me ≠ some q
  | _ => false

/-! ## The claims on runs -/

/-- The parts for an offer that are at hand when the event e meets the state s: the remembered votes, or those of a
Fill that e brings with the remembered votes for the rest. -/
def atHand (s : State) (e : Event) (o : Offer) : List (List Bytes) :=
  (o.shape.signers.filterMap (part s o.subject)).map (·.1) :: match e.brings C o.peer with
    | some (.fill _ sent) => (((readBits sent o.shape.signers.length).bind fun bits => gather C s o.subject o.shape.part
        (o.shape.signers.zip bits) (sent.drop ((o.shape.signers.length + 7) / 8))).map (·.map (·.1))).toList
    | _ => []

/-- At event i these parts are at hand and give m for the offer o of p, which p announced before. The parts give
the announced digest. -/
def Rebuilt (events : List Event) (p : ℕ) (m : Bytes) (i : ℕ) (o : Offer) (parts : List Bytes) : Prop :=
  (∃ e ∈ events[i]?, ∃ x ∈ (before C events i).wants, o ∈ x.offers ∧ parts ∈ atHand C (before C events i) e o) ∧
  o.peer = p ∧ (∃ e ∈ events.take i, e.brings C p = some (.announce o.subject o.frame o.digest)) ∧
  C.layout.shape o.frame = some o.shape ∧ C.hash (listInput o.subject o.frame (parts.map C.partDigest)) = o.digest ∧
  assemble C o.subject o.frame o.shape parts = some m

/-- The engine sent m to all at the time t, and k is m cut into frame and parts. -/
def Sent (events : List Event) (t : ℕ) (m : Bytes) (k : Kept) : Prop :=
  .broadcast t m ∈ events ∧ ∃ x ∈ readSubject m C.payload, cut C t x m [] = some k

/-- Rule 12. The engine itself sent m to all, m is of the epoch and was cut into parts, and the validator p announced. -/
def Shown (events : List Event) (p : ℕ) (m : Bytes) : Prop :=
  (∃ t k, Sent C events t m k) ∧ ours C m ∧ p < C.n ∧ ∃ e ∈ events, (e.brings C p).any (·.isAnnounce)

/-- What the engine is given under p came whole from p, or was rebuilt for an announcement of p, or is shown by rule 12.
A replayed vote came from p and names p as its signer. These hold for each first part of a run too. -/
def Sourced (events : List Event) (out : List Action) : Prop :=
  (∀ p m, .deliver p m ∈ out → (∃ t, .receive t p m ∈ events ∧ ¬isRelay m) ∨ Shown C events p m ∨
    ∃ i o parts, Rebuilt C events p m i o parts) ∧
  ∀ p m, .replay p m ∈ out → (∃ t, .vote t p m ∈ events) ∧
    ∃ x ∈ readSubject m C.payload, ∃ y ∈ readVarint m x.len, y.1 = p

/-- Each announcement that leaves is that of a certificate that the engine sent. -/
def Announces (events : List Event) (out : List Action) : Prop :=
  ∀ a, .broadcast a ∈ out → ∃ t m k, Sent C events t m k ∧ a = k.announce

/-- An announcement is answered at most once for each peer. An announcement that arrives draws at most one Ask, and
an Ask at most one Fill or Refuse. An Ask has one bit and at most one print for each of at most m parts. -/
def Once (events : List Event) (out : List Action) : Prop :=
  (∀ p digest, digest.length = C.size → out.countP (·.sendsTo p 0x82 digest) ≤ out.countP (·.announces digest)) ∧
  (∀ p, out.countP (·.sendsTo p 0x81 []) ≤ events.countP fun e => (e.brings C p).any (·.isAnnounce)) ∧
  (∀ p, out.countP (·.sendsTo p 0x82 []) + out.countP (·.sendsTo p 0x83 []) ≤
    events.countP fun e => (e.brings C p).any (·.isAsk)) ∧
  ∀ m, (∀ f, ∀ sh ∈ C.layout.shape f, sh.signers.length ≤ m) → ∀ p a, .send p a ∈ out → Tagged 0x81 [] a →
    a.length ≤ 17 + C.size + (m + 7) / 8 + 8 * m

/-- The Fills that leave are those of the bills, and none leaves before the hold has passed since the engine sent
the certificate. Each is paid, or free since nothing is charged, or sent at a repeat. The price is at most the number
of other validators whose announcements of the slot arrived, of any epoch, less f, so a holder answers free while these are at most f. The numbers of
the cycles in which a peer is answered rise until they reach 2^64 - 1. If len bounds the length of each certificate that the engine sent to all and that splits,
kept or not, and that of its parts together, a peer pays in all at most N - 1 - f
lengths and share lengths for each announcement. -/
def Priced (events : List Event) (out : List Action) : Prop :=
  out.filter (fun a => match a with | .send _ m => Tagged 0x82 [] m | _ => false) =
      (bills C events).map (fun b => .send b.peer b.message) ∧
  (∀ b ∈ bills C events, (∃ t m k, Sent C events t m k ∧ k.digest = b.digest ∧ after t C.hold ≤ b.now) ∧
    (b.paid ∨ C.share = none ∨ b.repeated) ∧
    b.price ≤ ((List.range C.n).countP fun q => q ≠ b.peer ∧ events.any (·.names C q b.slot)) - C.faults) ∧
  (bills C events).Pairwise (fun a b => a.peer = b.peer → a.cycle < b.cycle ∨ top ≤ b.cycle) ∧
  ∀ share len p, C.share = some share → (∀ t m k, Sent C events t m k → k.length ≤ len) →
    (((bills C events).filter fun b => b.peer = p ∧ b.paid).map (·.amount)).sum ≤
      (C.n - 1 - C.faults) * len + share * len * out.countP (·.announces [])

/-- The price has a floor. Take a turn, and let its certificate have been kept since event j. Then the price is at
least the number of other validators whose announcements of the slot were counted since j, less f. The amount of a
bill is the price times the bytes of the parts, and a Fill holds these bytes, the digest and the bitmap. -/
def Floored (events : List Event) : Prop :=
  ∀ i, ∀ t ∈ turnsAt C events i, ∀ k ∈ keptFor t.state t.ask,
    (∀ j ≤ i, (∀ l, j ≤ l → l ≤ i → ∃ y ∈ (before C events l).kept, y.message = k.message) →
      ((List.range C.n).countP fun q => q ≠ t.ask.peer ∧
        (List.range' j (i - j)).any fun l => events[l]?.any (·.counted C (before C events l) q k.slot)) - C.faults ≤
        price C k t.ask.peer) ∧
    ∀ b ∈ t.bill C, ∃ bytes ≤ k.length, b.amount = bytes * b.price ∧
      b.message.length = 1 + C.size + (k.digests.length + 7) / 8 + bytes

/-- The bills are those of the turns. A turn takes the oldest due ask of its peer, and it serves a peer outside the
committee only if no ask of a validator is due. Within one tick, if a peer is sent three Fills, each other peer of its
kind with an ask that was due at the first has had a turn before the third, unless the count of cycles has run out. -/
def Ordered (events : List Event) : Prop :=
  bills C events = (List.range events.length).flatMap (fun i => (turnsAt C events i).filterMap (·.bill C)) ∧
  ∀ i, (∀ t ∈ turnsAt C events i, t.place < t.state.waiting.length ∧ oldest t.state t.now t.place ∧
      (C.n ≤ t.ask.peer → ∀ x ∈ t.state.waiting, x.ready ≤ t.now → C.n ≤ x.peer)) ∧
    ∀ a t₁ b t₂ c t₃ d, turnsAt C events i = a ++ t₁ :: b ++ t₂ :: c ++ t₃ :: d →
      (∀ t ∈ [t₁, t₂, t₃], (t.bill C).isSome ∧ t.ask.peer = t₁.ask.peer) → cycleOf C t₃.state t₃.ask.peer < top →
      ∀ x ∈ t₁.state.waiting, x.ready ≤ t₁.now → x.peer ≠ t₁.ask.peer → (x.peer < C.n ↔ t₁.ask.peer < C.n) →
      ∃ t ∈ b ++ c, t.ask.peer = x.peer

def Event.peer : Event → ℕ
  | .vote _ p _ | .receive _ p _ | .block _ p _ | .unplayed _ p _ => p
  | _ => 0

/-- **The bytes that stored counts**: certificates with their copies, votes, and the subjects and frames of offers.
Let each certificate that the engine sends take at most c bytes with its copy, and let the layout take no signature
over v bytes and no frame over g bytes. A subject has at most 31 bytes and a block digest. Lists of signers, digests,
the relay's own announcements, the goals of turns, waiting asks, pending actions and the states of peers are not counted. The states of peers run up to the highest peer
number in use, which the caller bounds. -/
def Stored (events : List Event) (s : State) : Prop :=
  (∀ c v g, (∀ t m k, Sent C events t m k → k.held ≤ c) → (∀ x, (C.layout.part x).isSome → x.length ≤ v) →
    (∀ x, (C.layout.shape x).isSome → x.length ≤ g) →
    stored s ≤ C.keepMost * c + C.n * C.votes * (41 + C.payload + v) + 2 * C.n * C.announced * (31 + C.payload + g)) ∧
  ∀ count, C.n ≤ count → (∀ e ∈ events, e.peer < count) →
    s.peers.length ≤ count ∧ s.waiting.length ≤ count * C.waiting

/-- All of the above, for one run. -/
def Holds (events : List Event) (s : State) (out : List Action) : Prop :=
  Inv C s ∧ Stored C events s ∧ Sourced C events out ∧ Announces C events out ∧ Once C events out ∧ Priced C events out ∧
    Floored C events ∧ Ordered C events

/-- The strings that are hashed for a certificate. -/
def hashed (subject frame : Bytes) (parts : List Bytes) : List Bytes :=
  listInput subject frame (parts.map C.partDigest) :: parts.map (ascii "certificate-relay/part" ++ ·)

/-- **What is given under a peer.** Take the run of one relay, and the runs of the relays that p's engine has used,
each with its events and actions. Let each announcement that reached the first from p have left one of these. Each certificate that the
first gives its engine under p came whole from p, or is shown by rule 12, or p's engine sent it to all. Else a string to be hashed
for it and another string to be hashed for a certificate that p's engine sent to all have one digest, and both strings are computed
from the runs. What an engine does with a certificate, and whom it blocks, is outside. -/
def Given (events : List Event) (out : List Action) (p : ℕ) (runs : List (Conf × List Event × List Action)) : Prop :=
  (∀ t a, .receive t p a ∈ events → Tagged 0x80 [] a → ∃ x ∈ runs, .broadcast a ∈ x.2.2) → ∀ m, .deliver p m ∈ out →
    (∃ t, .receive t p m ∈ events ∧ ¬isRelay m) ∨ Shown C events p m ∨ (∃ x ∈ runs, ∃ t, .broadcast t m ∈ x.2.1) ∨
    ∃ i o parts, ∃ z ∈ runs, ∃ t m' k, Rebuilt C events p m i o parts ∧ Sent z.1 z.2.1 t m' k ∧
      ∃ x ∈ hashed C o.subject o.frame parts, ∃ y ∈ hashed C o.subject o.frame (pieces k.parts k.digests.length k.part),
        k.announce = (Message.announce o.subject o.frame o.digest).encode ∧ x ≠ y ∧ C.hash x = C.hash y

/-- Two relays read the same bytes in the same way. -/
def Alike (D : Conf) : Prop := C.layout = D.layout ∧ C.hash = D.hash ∧ C.size = D.size ∧ C.payload = D.payload

/-- The numbers m, v and g of Once and Stored for lists among n validators. -/
def Lists.Sized (x : Lists) (n : ℕ) : Prop :=
  (∀ f, ∀ sh ∈ (x.layout n).shape f, sh.signers.length ≤ n ∧ f.length ≤ x.before + x.width + (n + 7) / 8 + 5 + x.after) ∧
    ∀ s, ((x.layout n).part s).isSome → s.length ≤ x.offset + x.part + 256

/-- The fields have the lengths that a reader expects. -/
def Message.Formed (size payload : ℕ) : Message → Prop
  | .announce subject _ digest => digest.length = size ∧ (readSubject subject payload).any (·.len = subject.length)
  | .ask digest salt _ => digest.length = size ∧ salt.length = 16
  | .fill digest _ | .refuse digest => digest.length = size

/-- What is written is read again, and a bitmap or message that is read has one encoding. -/
def Codes : Prop :=
  (∀ x < 2 ^ 64, ∀ a b : Bytes, readVarint (a ++ writeVarint x ++ b) a.length = some (x, (a ++ writeVarint x).length)) ∧
  (∀ (bits : List Bool) (b : Bytes), readBits (writeBits bits ++ b) bits.length = some bits) ∧
  (∀ l n bits, readBits l n = some bits → bits.length = n ∧ writeBits bits = l.take ((n + 7) / 8)) ∧
  (∀ size payload (x : Message), x.Formed size payload → Message.decode x.encode size payload = some x) ∧
  ∀ l size payload x, Message.decode l size payload = some x → x.encode = l

end Refine.ChainRelay.Spec
