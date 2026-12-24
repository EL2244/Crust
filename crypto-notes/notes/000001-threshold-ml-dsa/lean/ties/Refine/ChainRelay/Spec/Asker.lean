import Refine.ChainRelay.Spec.Holder
/-!
# Rules 3, 4, 5, 8, 9, 11 and 12: hearing, searching and delivering
-/
namespace Refine.ChainRelay.Spec
variable (C : Conf) (s : State) (now : ℕ)

/-! ## Rule 9 -/

/-- The engine is given m as a message from p. If p is a validator that is not blocked, the rounds wait for the engine once for each sender and slot while an offer for the slot stands. -/
def deliver (p : ℕ) (m : Bytes) : State :=
  let s₁ := s.admit p
  let slot := (readSubject m C.payload).filter fun x => x.epoch = C.epoch ∧ ¬(s₁.peer p).blocked ∧ p < C.n
  let s₂ := match slot.bind (s₁.wanted ·.slot) with
    | none => s₁
    | some w =>
      if p ∈ (s₁.want w).gave then s₁.mark p (max s.step 1)
      else s₁.onWant w fun x =>
        { x with gave := x.gave ++ [p], given := x.given ++ [(p, after now C.timeout)], due := some (after now C.timeout) }
  s₂.emit (.deliver p m)

/-- The rounds go on when the last sender for which they wait has timed out, or at once if none is left. -/
def Want.blocked (x : Want) (now p : ℕ) : Want :=
  let given := x.given.filter (·.1 ≠ p)
  if (x.given.any (·.1 = p)) ∨ (x.parked.isSome ∧ given = []) then
    { x with given, due := some ((given.map (·.2)).max?.getD now) }
  else { x with given }

def block (p : ℕ) (blocked : Bool) : State :=
  let s₁ := (s.admit p).onPeer p fun x => { x with blocked }
  if ¬blocked then s₁ else
  let s₂ := s₁.onPeer p fun x => { x with votes := x.votes.filter (now < ·.pinned) }
  let s₃ := drained C { s₂ with waiting := s₂.waiting.filter (·.peer ≠ p) } now
  { s₃ with wants := s₃.wants.map (·.blocked now p) }

/-! ## Rule 3 -/

/-- A new digest replaces the old offer, for which a round may still wait. -/
def Want.hear (x : Want) (o : Offer) (due : ℕ) : Want :=
  let y := match x.offers.findIdx? (·.peer = o.peer) with
    | some k => x.onOffer k fun old =>
        { (if old.digest = o.digest then old else { o with running := old.running }) with fresh := true }
    | none => { x with offers := x.offers ++ [o] }
  { y with due := some (x.due.getD due) }

/-- The slot joins the wanted if it is new. The result holds its place. -/
def join (slot : Slot) : ℕ × State :=
  match s.wanted slot with
  | some w => (w, s)
  | none => (s.wants.findIdx (slot.below ·.slot), { s with wants := insertBy (·.slot.below ·.slot) { slot } s.wants })

/-- The rounds for the slot wait for p, or for the engine to take up what p gave. -/
def awaited (p : ℕ) (slot : Slot) : Bool :=
  (s.wants.find? (·.slot = slot)).any fun x => (x.offers.any fun o => o.peer = p ∧ o.running) || x.given.any (·.1 = p)

/-- With the last offer the slot goes, and the senders for which its rounds wait are marked. -/
def withdraw (p : ℕ) (slot : Slot) : State :=
  let s₁ := s.onPeer p fun x => { x with announced := x.announced.filter (· ≠ slot) }
  match s.wanted slot with
  | none => s₁
  | some w =>
    let offers := (s.want w).offers.filter (·.peer ≠ p)
    if offers = [] then (s.want w).given.foldl (fun t g => t.mark g.1 (max s.step 1)) { s₁ with wants := s.wants.eraseIdx w }
    else s₁.onWant w fun x => { x with offers }

/-- Offers below the highest give way, but those for which the rounds wait stay while there is room. -/
def trim (p : ℕ) : State :=
  let low := (s.peer p).announced.take ((s.peer p).announced.length - C.announced)
  let asked := low.filter (awaited s p)
  (low.filter (!awaited s p ·) ++ asked.take (asked.length - C.announced)).foldl (withdraw · p) s

/-- The reply is false if the announcement is malformed. -/
def announced (p : ℕ) (subject frame digest : Bytes) : Bool × State :=
  match (readSubject subject C.payload).bind fun x => (C.layout.shape frame).map (x, ·) with
  | none => (false, s)
  | some (x, shape) =>
    if x.epoch ≠ C.epoch ∨ C.n ≤ p then (true, s) else
    let s₁ := s.onPeer p fun y => { y with since := plus y.since 1 }
    let s₂ := drained C { s₁ with waiting := s₁.waiting.filter fun w => w.peer ≠ p ∨ ¬x.slot.covers w.slot } now
    let s₃ := match s₂.kept.findIdx? (·.slot = x.slot) with
      | some k => { s₂ with kept := s₂.kept.modify k fun y => { y with heard := add y.heard p } }
      | none => s₂
    if s₃.holds x.slot then (true, s₃) else
    let (w, s₄) := join s₃ x.slot
    let s₅ := s₄.onWant w (·.hear { peer := p, subject, frame, digest, shape } (after now C.grace))
    (true, trim C (s₅.onPeer p fun y => { y with announced := addSlot y.announced x.slot }) p)

/-! ## Rule 8 -/

/-- The remembered vote of a signer on a subject, with its digest. -/
def part (subject : Bytes) (signer : ℕ) : Option (Bytes × Bytes) :=
  ((s.peer signer).votes.find? (·.subject = subject)).map fun v => (v.part, v.digest)

/-- The certificate with this subject and frame and these parts. -/
def assemble (subject frame : Bytes) (sh : Shape) (parts : List Bytes) : Option Bytes :=
  let body := frame.take sh.head ++ parts.flatten ++ frame.drop (frame.length - sh.tail)
  (C.layout.restore body).map fun back => subject ++ back.getD body

/-- The certificate that the offer announced, if these parts give its digest. -/
def rebuild (o : Offer) (parts : List (Bytes × Bytes)) : Option Bytes :=
  if o.digest = C.hash (listInput o.subject o.frame (parts.map (·.2)))
  then assemble C o.subject o.frame o.shape (parts.map (·.1)) else none

def Want.offer (x : Want) (k : ℕ) : Offer := x.offers.getD k ⟨0, [], [], [], ⟨[], 0, 0, 0⟩, false, none, false, none⟩

/-- The places of the slot and the offer of the unanswered ask to p for this digest. -/
def openAsk (p : ℕ) (digest : Bytes) : Option (ℕ × ℕ) :=
  (s.peer p).announced.findSome? fun slot => do
    let w ← s.wanted slot
    let k ← (s.want w).offers.findIdx? fun o => o.peer = p ∧ o.opened.isSome ∧ o.digest = digest
    some (w, k)

/-- After a refusal or a failed test the next round is due at once, unless the ask was late, other asks of the newest round are running or the rounds wait for the engine. -/
def failed (p : ℕ) (digest : Bytes) : State :=
  match openAsk s p digest with
  | none => s
  | some (w, k) =>
    let s₁ := s.onWant w (·.onOffer k fun o => { o with opened := none, running := false })
    if ¬((s.want w).offer k).running then s₁ else
    let x := s₁.want w
    if x.given = [] ∧ ¬x.offers.any fun o => o.running ∧ o.opened.any (x.began ≤ ·)
    then (s₁.mark p s.step).onWant w fun y => { y with due := some now } else s₁.mark p s.step

/-- The parts that were sent, and the remembered votes for the rest. -/
def gather (subject : Bytes) (len : ℕ) : List (ℕ × Bool) → Bytes → Option (List (Bytes × Bytes))
  | [], _ => some []
  | (_, true) :: rest, sent =>
    (gather subject len rest (sent.drop len)).map ((sent.take len, C.partDigest (sent.take len)) :: ·)
  | (j, false) :: rest, sent => (part s subject j).bind fun x => (gather subject len rest sent).map (x :: ·)

/-- The reply is false if the answer is malformed or fails the test of the digest. -/
def filled (p : ℕ) (digest sent : Bytes) : Bool × State :=
  match openAsk s p digest with
  | none => (true, s)
  | some (w, k) =>
    let o := (s.want w).offer k
    let head := (o.shape.signers.length + 7) / 8
    match (readBits sent o.shape.signers.length).filter fun b => sent.length = head + b.count true * o.shape.part with
    | none => (false, failed s now p digest)
    | some bits =>
      match gather C s o.subject o.shape.part (o.shape.signers.zip bits) (sent.drop head) with
      | none => (true, failed s now p digest)
      | some parts =>
        match rebuild C o parts with
        | none => (false, failed s now p digest)
        | some m =>
          let s₁ := s.onWant w (·.onOffer k fun y => { y with opened := none, running := false, answer := some (C.hash m) })
          (true, deliver C (s₁.count fun c => { c with pulled := plus c.pulled 1 }) now p m)

/-! ## Rules 11 and 12 -/

/-- An announcement of the validator p sets a turn if an offer stands and none is set. If for a timeout no message of p
came on the vote channel and nothing was shown under p, the engine is given the certificate announced last under p. -/
def heed (p : ℕ) : State :=
  let s₁ := { s with turn := if s.turn = none ∧ s.wants ≠ [] then some (after now C.timeout) else s.turn }
  match s.kept.getLast?.filter fun _ => (s.peer p).heard ≤ now with
  | some k => (s₁.onPeer p fun y => { y with heard := after now C.timeout }).emit (.deliver p k.message)
  | none => s₁

/-- A message arrives on the certificate channel. -/
def receive (p : ℕ) (m : Bytes) : State :=
  if ¬isRelay m then deliver C s now p m else
  let s₁ := s.admit p
  if (s₁.peer p).blocked ∨ C.me = some p then s₁ else
  let (fine, s₂) := match Message.decode m C.size C.payload with
    | some (.announce subject frame digest) =>
      let r := announced C s₁ now p subject frame digest
      (r.1, if r.1 ∧ p < C.n ∧ ours C subject then heed C r.2 now p else r.2)
    | some (.ask digest salt held) => asked C s₁ now p digest salt held
    | some (.fill digest parts) => filled C s₁ now p digest parts
    | some (.refuse digest) => (true, failed s₁ now p digest)
    | none => (false, s₁)
  if fine then s₂ else s₂.count fun c => { c with malformed := plus c.malformed 1 }

end Refine.ChainRelay.Spec
