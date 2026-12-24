import Refine.ChainRelay.Spec.State
/-!
# Rules 1, 2, 6, 7, 10 and 12: announcing, remembering votes, answering and replaying
-/
namespace Refine.ChainRelay.Spec
variable (C : Conf) (s : State) (now : ℕ)

/-! ## Rule 10 -/

/-- The engine has voted in a view, or has left it. -/
def reach (view : ℕ) : State :=
  if view ≤ s.reached then s
  else if C.replay ∧ (s.peers.any fun p => p.votes.any fun v => v.early ∧ view ≤ v.slot.view) ∧ s.replay = none
  then { s with reached := view, replay := some (after now slack), owed := view }
  else { s with reached := view }

/-- An early vote for a view to which the engine has now come. -/
def owes (v : Vote) : Bool := v.early ∧ s.owed ≤ v.slot.view ∧ v.slot.view ≤ plus s.reached 1

def replay : State :=
  let out := s.peers.zipIdx.flatMap fun (p, i) =>
    if p.blocked then [] else (p.votes.filter (owes s)).map fun v => Action.replay i v.message
  { s with
    replay := none
    peers := s.peers.map fun p =>
      if p.blocked then p else { p with votes := p.votes.map fun v => if owes s v then { v with early := false } else v }
    actions := s.actions ++ out
    counts := { s.counts with replayed := plus s.counts.replayed out.length } }

/-- A replayed vote found no room on its way to the engine. -/
def unplayed (signer : ℕ) (m : Bytes) : State :=
  match (s.peer signer).votes.findIdx? (·.message = m) with
  | none => s
  | some k =>
    { s.onPeer signer (·.onVote k fun v => { v with early := true }) with
      counts := { s.counts with replayed := s.counts.replayed - 1 }
      replay := some (s.replay.getD (after now slack)) }

/-! ## Rule 1 -/

/-- A finalization that the engine sent before covers the slot and is of another slot. -/
def passed (slot : Slot) : Bool :=
  s.finalized.any fun v => slot.view < v ∨ (v = slot.view ∧ slot.kind ≠ .finalize)

/-- Rule 9. The mark of one holder whose answer is this certificate is cleared. -/
def thank (slot : Slot) (m : Bytes) : State :=
  match (s.wants.find? (·.slot = slot)).bind (·.offers.find? (·.answer = some (C.hash m))) with
  | some o => s.mark o.peer 0
  | none => s

/-- The validators whose offers stand for a slot that the engine lacks. -/
def announcers (slot : Slot) : List ℕ := ((s.wants.find? (·.slot = slot)).map (·.offers.map (·.peer))).getD []

def Peer.forget (p : Peer) (slot : Slot) : Peer :=
  { p with announced := p.announced.filter (!slot.covers ·), votes := p.votes.filter (!slot.covers ·.slot) }

/-- The slot is held, and the offers and votes that it covers are forgotten. The 1,024 highest slots above the finalization stay. -/
def markHeld (slot : Slot) : State :=
  let s' : State :=
    if slot.kind = .finalize ∧ s.finalized.all (· < slot.view) then
      { s with finalized := some slot.view, held := s.held.filter (slot.view < ·.view) }
    else if s.holds slot then s
    else { s with held := if 1024 < (addSlot s.held slot).length then (addSlot s.held slot).tail else addSlot s.held slot }
  { s' with wants := s'.wants.filter (!slot.covers ·.slot), peers := s'.peers.map (·.forget slot) }

/-- The count pieces of len bytes at the front of l. -/
def pieces (l : Bytes) (count len : ℕ) : List Bytes := (List.range count).map fun j => (l.drop (j * len)).take len

/-- The body in the order of frame and parts, and whether it is a copy, if the layout restores it. -/
def arranged (body : Bytes) : Option (Bytes × Bool) := do
  let a ← C.layout.arrange body
  let back ← C.layout.restore (a.getD body)
  if back.getD (a.getD body) = body then some (a.getD body, a.isSome) else none

/-- A certificate cut into frame and parts, if they join again to the same bytes. -/
def cut (x : Subject) (m : Bytes) (heard : List ℕ) : Option Kept := do
  let (body, copied) ← arranged C (m.drop x.len)
  let frame ← C.layout.frame body
  let sh ← C.layout.shape frame
  let stop := sh.head + sh.signers.length * sh.part
  guard (body.length = stop + sh.tail ∧ body.take sh.head = frame.take sh.head ∧
    body.drop stop = frame.drop (frame.length - sh.tail))
  let parts := (body.drop sh.head).take (sh.signers.length * sh.part)
  let digests := (pieces parts sh.signers.length sh.part).map C.partDigest
  let digest := C.hash (listInput (m.take x.len) frame digests)
  some { slot := x.slot, digest, message := m, parts, part := sh.part, digests,
         held := m.length + if copied then body.length else 0
         announce := (Message.announce (m.take x.len) frame digest).encode
         first := now, last := now, taken := [], repeated := false, heard }

/-- The certificate to announce, and the others that stay kept. A repeat is taken from the store. -/
def recall (x : Subject) (m : Bytes) (heard : List ℕ) : Option (Kept × List Kept) :=
  match (s.kept.findIdx? (·.slot = x.slot)).bind fun k => (s.kept[k]?.filter (·.message = m)).map (·, k) with
  | some (old, k) => some ({ old with repeated := true }, s.kept.eraseIdx k)
  | none => (cut C now x m heard).map fun new => (new, s.kept.filter fun o => o.slot ≠ new.slot ∧ o.digest ≠ new.digest)

/-- The oldest go while there are too many, or they are old and more than the least number are left. -/
def unexpired : List Kept → List Kept
  | [] => []
  | k :: rest =>
    if C.keepMost < rest.length + 1 ∨ (C.keepLeast < rest.length + 1 ∧ after k.last C.keep < now)
    then unexpired rest else k :: rest

def expire : State := { s with kept := unexpired C now s.kept }

def announce (k : Kept) : State :=
  expire C { s with
    earned := plus s.earned (min (C.share.getD 0 * k.length) top)
    actions := s.actions ++ [.broadcast k.announce]
    counts := { s.counts with announced := plus s.counts.announced 1 }
    kept := s.kept ++ [{ k with last := now, taken := [] }] } now

/-- The engine sends m to all. The reply is false if m is to pass whole. -/
def broadcast (m : Bytes) : Bool × State :=
  match (readSubject m C.payload).filter (·.epoch = C.epoch) with
  | none => (false, s)
  | some x =>
    if passed s x.slot then (true, s) else
    let s₁ := markHeld (thank C s x.slot m) x.slot
    let s₂ := if x.slot.kind = .notarize then s₁ else reach C s₁ now x.slot.view
    if C.me = none then (true, s₂) else
    match recall C s₂ now x m (announcers s x.slot) with
    | some (k, rest) => (true, announce C { s₂ with kept := rest } now k)
    | none => (false, s₂.count fun c => { c with whole := plus c.whole 1 })

/-! ## Rule 2 -/

/-- The oldest vote that is not pinned gives way. -/
def remember (p : ℕ) (v : Vote) : State :=
  s.onPeer p fun x =>
    { x with votes := if C.votes < x.votes.length + 1 then (x.votes ++ [v]).eraseP (·.pinned ≤ now) else x.votes ++ [v] }

def readVote (p : ℕ) (m : Bytes) : State :=
  match (readSubject m C.payload).bind fun x => (readVarint m x.len).map (x, ·) with
  | none => s
  | some (x, signer, i) =>
    if x.epoch ≠ C.epoch ∨ signer ≠ p ∨ C.n ≤ p ∨ (s.peer p).blocked then s else
    let s₁ := if C.me = some p then reach C s now x.slot.view else s
    if s₁.holds x.slot ∨ ((s₁.peer p).voted (m.take x.len)).isSome then s₁ else
    match C.layout.part (m.drop i) with
    | none => s₁
    | some part => remember C s₁ now p
        { slot := x.slot, message := m, subject := m.take x.len, part, digest := C.partDigest part,
          early := s₁.reached = 0 ∨ plus s₁.reached 1 < x.slot.view, pinned := 0 }

/-- The bytes begin with a subject of the relay's epoch. -/
def ours (m : Bytes) : Bool := (readSubject m C.payload).any fun x => x.epoch = C.epoch

/-- Rule 12. Each message from a validator on the vote channel, of any form, puts off its showing for a timeout. -/
def heardOf (p : ℕ) : State := if p < C.n then s.onPeer p fun y => { y with heard := after now C.timeout } else s

def vote (p : ℕ) (m : Bytes) : State := readVote C (heardOf C s now p) now p m

/-! ## Rule 6 -/

/-- For each part, whether the asker shows no print of it or a wrong one. -/
def missing (salt : Bytes) : List (Bytes × Bool) → Bytes → List Bool
  | [], _ => []
  | (d, true) :: rest, prints => decide (prints.take 8 ≠ C.print salt d) :: missing salt rest (prints.drop 8)
  | (_, false) :: rest, prints => true :: missing salt rest prints

def State.ask (s : State) (i : ℕ) : Waiting := s.waiting.getD i ⟨0, ⟨0, .notarize⟩, [], [], 0, 0⟩

/-- The first of a peer's waiting asks for the lowest slot. Its oldest ask stays out if it has another. -/
def lowest (p : ℕ) : Option ℕ :=
  let own := (List.range s.waiting.length).filter fun i => (s.ask i).peer = p
  (least (fun i j => (s.ask i).slot.below (s.ask j).slot) own.tail).or own.head?

def turnAway (i : ℕ) : State :=
  refuse (drained C { s with waiting := s.waiting.eraseIdx i } now) (s.ask i).peer (s.ask i).digest

/-- An ask that is taken waits. If the peer has too many, the lowest but for the oldest is refused. -/
def queue (x : Waiting) : State :=
  let s₁ := { s with waiting := s.waiting ++ [x] }
  match lowest s₁ x.peer with
  | some i => if C.waiting < s₁.waiting.countP (·.peer = x.peer) then turnAway C s₁ now i else s₁
  | none => s₁

/-- The reply is false if the ask is malformed. -/
def asked (p : ℕ) (digest salt held : Bytes) : Bool × State :=
  match (s.kept.findIdx? (·.digest = digest)).bind fun k => s.kept[k]?.map (·, k) with
  | none => (true, refuse s p digest)
  | some (x, k) =>
    let prints := held.drop ((x.digests.length + 7) / 8)
    match (readBits held x.digests.length).filter fun bits => prints.length = bits.count true * 8 with
    | none => (false, s)
    | some bits =>
      if p ∈ x.taken then
        (true, if s.waiting.any fun w => w.peer = p ∧ w.digest = digest then s else refuse s p digest)
      else
        let s₁ := { s with kept := s.kept.set k { x with taken := x.taken ++ [p] } }.stepped
        (true, queue C s₁ now ⟨p, x.slot, digest, missing C salt (x.digests.zip bits) prints,
          max now (after x.first C.hold), (draw C s₁).2⟩)

/-! ## Rule 7 -/

/-- The cycle in which a peer is answered next. -/
def cycleOf (p : ℕ) : ℕ := max (s.peer p).cycle (if p < C.n then s.cycle else s.outer)
/-- Validators go first, then lower cycles, then lower tosses. -/
def turn (x : Waiting) : List ℕ := [if x.peer < C.n then 0 else 1, cycleOf C s x.peer, x.toss]
/-- Ask i is the oldest of its peer's asks that are due. -/
def oldest (i : ℕ) : Bool :=
  (s.ask i).ready ≤ now ∧ ∀ j < i, ¬((s.ask j).ready ≤ now ∧ (s.ask j).peer = (s.ask i).peer)
/-- The ask that is answered now, if the pace allows one. -/
def next : Option ℕ :=
  if now < s.freeAt then none
  else least (fun i j => turn C s (s.ask i) < turn C s (s.ask j)) ((List.range s.waiting.length).filter (oldest s now))

/-- The validators other than the asker that are counted as announcers of the slot (rules 1 and 3), less f. -/
def price (k : Kept) (p : ℕ) : ℕ := k.heard.length - (if p ∈ k.heard then 1 else 0) - C.faults
/-- The asker's credit, cut to N - 1 - f lengths of the certificate. -/
def credit (k : Kept) (p : ℕ) : ℕ :=
  min (plus (s.peer p).credit (s.earned - (s.peer p).mark)) (k.length * (C.n - 1 - C.faults))
/-- The credit covers the price of count parts. -/
def pays (k : Kept) (p count : ℕ) : Bool := count * k.part * price C k p ≤ credit C s k p
/-- The parts are sent at no charge, for their price, or by lot at a repeat. -/
def sends (k : Kept) (p count toss : ℕ) : Bool :=
  C.share.all fun share => pays C s k p count ∨ (k.repeated ∧ toss % price C k p < share)
def charge (k : Kept) (p count : ℕ) : State :=
  let cost := if C.share.isSome ∧ pays C s k p count then count * k.part * price C k p else 0
  s.onPeer p fun x => { x with credit := credit C s k p - cost, mark := s.earned }

/-- The bitmap of the missing parts, then these parts. -/
def Kept.fill (k : Kept) (missing : List Bool) : Bytes :=
  writeBits missing ++ (((pieces k.parts missing.length k.part).zip missing).filter (·.2)).flatMap (·.1)
/-- The certificate for which an ask waits. -/
def keptFor (x : Waiting) : Option Kept := s.kept.find? fun k => k.digest = x.digest ∧ k.digests.length = x.missing.length

def answer (i : ℕ) : State :=
  let x := s.ask i
  let c := cycleOf C s x.peer
  let s₁ := { s with waiting := s.waiting.eraseIdx i }
  let s₂ := drained C (if x.peer < C.n then { s₁ with cycle := c } else { s₁ with outer := c }) now
  match keptFor s x with
  | none => refuse s₂ x.peer x.digest
  | some k =>
    let s₃ := charge C s₂ k x.peer (x.missing.count true)
    if sends C s k x.peer (x.missing.count true) x.toss then
      let fill := (Message.fill x.digest (k.fill x.missing)).encode
      { s₃.onPeer x.peer fun y => { y with cycle := plus c 1 } with
        freeAt := match C.rate with
          | some rate => after (max s.freeAt (now - slack)) (min (fill.length * 10 ^ 9) top / rate)
          | none => s.freeAt
        counts := { s.counts with filled := plus s.counts.filled 1, filledBytes := plus s.counts.filledBytes fill.length }
        actions := s.actions ++ [.send x.peer fill] }
    else refuse s₃ x.peer x.digest

def serveOne : State := match next C s now with
  | some i => answer C s now i
  | none => s
/-- Each answer or refusal takes one waiting ask. -/
def serve : State := (serveOne C · now)^[s.waiting.length] s

end Refine.ChainRelay.Spec
