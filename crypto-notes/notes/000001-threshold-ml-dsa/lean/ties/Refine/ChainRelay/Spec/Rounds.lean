import Refine.ChainRelay.Spec.Asker
/-!
# Rules 4, 5 and 11: the rounds of a search, turns, and the passing of time
-/
namespace Refine.ChainRelay.Spec
variable (C : Conf) (s : State) (now : ℕ)

/-! ## Rule 4 -/

def Offer.live (o : Offer) (now keep : ℕ) : Bool := o.fresh ∨ o.opened.any (now < after · keep)
def real (x : Want) : Bool := C.faults < x.offers.countP (·.live now C.keep)
/-- The highest finalization that covers slot w and is real or with the engine. -/
def better (w : ℕ) : Option ℕ :=
  ((List.range s.wants.length).filter fun v =>
    w < v ∧ (s.want v).slot.covers (s.want w).slot ∧ ((s.want v).given ≠ [] ∨ real C now (s.want v))).getLast?
def due : List ℕ := (List.range s.wants.length).filter fun w => (s.want w).due.any (· ≤ now)

/-- The round ends. If it waited for senders in vain, they are marked and the search starts again. -/
def close (w : ℕ) : State :=
  ((s.want w).given.foldl (fun t g => t.mark g.1 (max s.step 1)) s).onWant w fun x =>
    { (if x.given = [] then x else { x with reach := 0, asked := [] }) with given := [], due := some (after now C.timeout) }

/-- The reply is true if slot w waits. -/
def park (w : ℕ) : Bool × State :=
  match better C s now w with
  | none => (false, s)
  | some v =>
    let x := s.want w
    let handed := if x.given = [] then x.reach else 0
    if (s.want v).given = [] ∧ ¬real C now x ∧ 0 < x.reach then (false, s) else
    let s₁ := if (s.want v).given = [] ∧ real C now x ∧ (s.want v).reach ≤ handed
      then s.onWant v fun y => { y with reach := handed, due := some now } else s
    (true, (close C s₁ now w).onWant w fun y => { y with parked := some (s₁.want v).reach })

/-- The slots that were due and now wait. -/
def parkDue : List ℕ × State :=
  (due s now).foldl (fun (parked, t) w => (if (park C t now w).1 then parked ++ [w] else parked, (park C t now w).2)) ([], s)

/-! ## Rule 5 -/

def Offer.late (o : Offer) (now timeout : ℕ) : Bool := o.running ∧ o.opened.all (after · timeout ≤ now)
/-- Holders that have left an ask unanswered for a timeout are marked. -/
def markLate : State :=
  { s with
    wants := s.wants.map fun x =>
      { x with offers := x.offers.map fun o => if o.late now C.timeout then { o with running := false } else o }
    peers := s.peers.mapIdx fun p y =>
      if s.wants.any (·.offers.any fun o => o.late now C.timeout ∧ o.peer = p) then { y with failed := s.step } else y }

/-- The vote is remembered, and it is pinned or fewer than half of the signer's places are. -/
def canPin (subject : Bytes) (signer : ℕ) : Bool :=
  (s.peer signer).votes.any fun v => v.subject = subject ∧
    (2 * (s.peer signer).votes.countP (now < ·.pinned) < C.votes ∨ now < v.pinned)
def pin (subject : Bytes) (signer : ℕ) : State :=
  match (s.peer signer).voted subject with
  | some k =>
    if canPin C s now subject signer then s.onPeer signer (·.onVote k fun v => { v with pinned := after now C.keep }) else s
  | none => s

/-- The signers' votes are pinned in turn. The result holds a bit for each signer and the prints. -/
def claim (subject salt : Bytes) : List ℕ → State → List Bool × Bytes × State
  | [], t => ([], [], t)
  | j :: rest, t =>
    let pins := canPin C t now subject j
    let (bits, prints, u) := claim subject salt rest (pin C t now subject j)
    (pins :: bits, (if pins then ((part t subject j).map (C.print salt ·.2)).getD [] else []) ++ prints, u)

/-- Offer k of the slot x, which is out of the state for its round, is asked. -/
def ask (salt : Bytes) (x : Want) (k : ℕ) : State × Want :=
  let o := x.offer k
  let (bits, prints, s₁) := claim C now o.subject salt o.shape.signers s
  let s₂ := (s₁.emit (.send o.peer (Message.ask o.digest salt (writeBits bits ++ prints)).encode)).count
    fun c => { c with asked := plus c.asked 1 }
  (s₂.onPeer o.peer fun y => { y with since := 0, asked := s.step },
   { x.onOffer k fun y => { y with fresh := false, opened := some now, running := true } with
     asked := add x.asked o.peer, reach := if o.peer ∈ x.asked then x.reach else plus x.reach 1 })

/-- The parts that an ask cannot claim. -/
def lacking (o : Offer) : ℕ := o.shape.signers.length - o.shape.signers.countP (canPin C s now o.subject)

/-- The first width offers are asked, and more while the parts that are lacking (gap) make at most width half
certificates, as long as the asks count for no more than share certificates (most). -/
def round (salt : Bytes) (width : ℕ) : List ℕ → ℕ → ℕ → ℕ → State × Want → State × Want
  | [], _, _, _, r => r
  | k :: rest, count, gap, most, (t, x) =>
    let parts := (x.offer k).shape.signers.length
    let most := most + cost (max (lacking C t now (x.offer k)) C.faults) parts
    if (width ≤ count ∧ width * 1024 < 2 * gap) ∨ (0 < count ∧ C.share.any (· * 1024 < most)) then (t, x)
    else round salt width rest (count + 1) (gap + cost (lacking C t now (x.offer k)) parts) most (ask C t now salt x k)

/-- A round waits for p. -/
def busy (p : ℕ) : Bool := s.wants.any (·.offers.any fun o => o.running ∧ o.peer = p)

/-- The keys of rule 5 for an offer of x, of whose parts missing are not remembered, then the toss byte by byte. -/
def keys (x : Want) (o : Offer) (missing secret : ℕ) (waits : Bool) : List ℕ :=
  let y := s.peer o.peer
  let parts := o.shape.signers.length
  let short : Bool :=
    y.since * C.share.getD top * parts < min (max missing C.faults) parts * (x.offers.length - (1 + C.faults))
  [(decide (0 < y.failed)).toNat, waits.toNat, y.failed, short.toNat, (y.voted o.subject).isNone.toNat,
    cost missing parts, y.asked] ++
    (C.hash (ascii "certificate-relay/order" ++ be 8 secret ++ be 4 o.peer)).map (·.val)

/-- What a round does with the fresh offers: those to ask with their keys, in order, the first that the remembered
votes rebuild, and those that they rebuild from senders for which the rounds have waited before. -/
structure Survey where
  order : List (List ℕ × ℕ) := []
  rebuilt : Option (ℕ × Bytes) := none
  again : List (ℕ × Bytes) := []

def look (x : Want) (secret : ℕ) (waits : Bool) (v : Survey) (k : ℕ) : Survey :=
  let o := x.offer k
  let parts := o.shape.signers.filterMap (part s o.subject)
  let missing := o.shape.signers.length - parts.length
  match if missing = 0 then rebuild C o parts else none with
  | some m => if o.peer ∈ x.gave then { v with again := v.again ++ [(k, m)] } else { v with rebuilt := some (k, m) }
  | none =>
    if o.running then v
    else { v with order := insertBy (·.1 < ·.1) (keys C s x o missing secret waits, k) v.order }

def survey (x : Want) (secret : ℕ) : Survey :=
  (List.range x.offers.length).foldl (fun v k =>
    if v.rebuilt = none ∧ (x.offer k).fresh ∧ ¬(s.peer (x.offer k).peer).blocked
    then look C s x secret (busy s (x.offer k).peer) v k else v) {}

/-- Rule 9. A second certificate from a sender marks it and stops no round. -/
def giveAgain (r : State × Want) (a : ℕ × Bytes) : State × Want :=
  let p := (r.2.offer a.1).peer
  (((r.1.mark p r.1.step).count fun c => { c with rebuilt := plus c.rebuilt 1 }).emit (.deliver p a.2),
   r.2.onOffer a.1 fun o => { o with fresh := false })

/-- The search ends if no ask is running. -/
def Want.rest (x : Want) : Want := if x.offers.any (·.running) then x else { x with due := none, reach := 0, asked := [] }

/-- One round for slot w. The slot is out of the state meanwhile, so only other slots count as waiting. -/
def pursue (w : ℕ) : State :=
  let s₁ := (close C s now w).stepped
  let (salt, secret) := draw C s₁
  let old := s₁.want w
  let x := { old with reach := max old.reach (old.parked.getD 0), parked := none, began := now }
  let s₂ := { s₁ with wants := s₁.wants.set w { slot := old.slot } }
  let v := survey C s₂ x secret
  let (s₃, y) := v.again.foldl giveAgain (s₂, x)
  match v.rebuilt with
  | some (k, m) =>
    let s₄ := { s₃ with wants := s₃.wants.set w (y.onOffer k fun o => { o with fresh := false }) }
    deliver C (s₄.count fun c => { c with rebuilt := plus c.rebuilt 1 }) now (y.offer k).peer m
  | none =>
    let z := if v.order = [] then y.rest else y
    let (s₄, u) := round C now salt (plus z.reach 1) (v.order.map (·.2)) 0 0 0 (s₃, z)
    { s₄ with wants := s₄.wants.set w u }

/-! ## Rule 11 -/

/-- What one half of a turn has found, from the highest slot down: whether an unblocked validator has a fresh offer,
for each such validator the slot of its highest fresh offer whose ask does not run, and the offer to ask, as the step of
its validator's last ask in this half, the place of the slot and the place of the offer. -/
structure Found where
  fresh : Bool := false
  met : List (ℕ × Slot) := []
  first : Option (ℕ × ℕ × ℕ) := none

def Found.meet (t : Found) (step w k : ℕ) : Found :=
  if t.first.all (step < ·.1) then { t with first := some (step, w, k) } else t

def goalOf (l : List (ℕ × Slot)) (p : ℕ) : Option Slot := (l.find? (·.1 = p)).map (·.2)
/-- The slot lies above all that are listed as held. -/
def above (slot : Slot) : Bool := s.held.getLast?.all (·.below slot)
/-- The last turn noted a goal for p, and the engine holds neither it nor, in the first half, a higher slot. -/
def short (second : Bool) (p : ℕ) : Bool :=
  (goalOf (if second then s.goals.2 else s.goals.1) p).any fun x => ¬s.holds x ∧ (second ∨ above s x)

/-- Offer k of slot w. If the rounds wait for the engine, or its validator has no goal left, it is noted and not asked. -/
def scanOffer (second : Bool) (w : ℕ) (waits : Bool) (t : Found) (k : ℕ) : Found :=
  let o := (s.want w).offer k
  let y := s.peer o.peer
  if ¬o.fresh ∨ y.blocked then t
  else if o.running ∨ (goalOf t.met o.peer).isSome then { t with fresh := true }
  else if waits ∨ ¬short s second o.peer then { t with fresh := true, met := t.met ++ [(o.peer, (s.want w).slot)] }
  else ({ t with fresh := true, met := t.met ++ [(o.peer, (s.want w).slot)] } : Found).meet
    (if second then y.turned.2 else y.turned.1) w k

/-- Slot w, with the note whether the rounds for a finalization from w on wait for the engine. -/
def scanSlot (second : Bool) (r : Found × Bool) (w : ℕ) : Found × Bool :=
  let x := s.want w
  let covered : Bool := r.2 ∨ (x.given ≠ [] ∧ x.slot.kind = .finalize)
  (if (if second then decide (x.slot.kind = .finalize) else above s x.slot)
    then (List.range x.offers.length).foldl (scanOffer s second w (x.given ≠ [] ∨ covered)) r.1 else r.1, covered)

/-- The first half reads the slots above all held ones, and the second half reads the finalizations. -/
def scan (second : Bool) : Found := ((List.range s.wants.length).reverse.foldl (scanSlot s second) ({}, false)).1

/-- The search of the slot keeps its reach, and a round is set if none is. -/
def askInTurn (second : Bool) (w k : ℕ) : State :=
  let s₁ := s.stepped
  let x := s₁.want w
  let r := ask C { s₁ with wants := s₁.wants.set w { slot := x.slot } } now (draw C s₁).1 x k
  let z := { r.2 with reach := x.reach, asked := x.asked, due := some (x.due.getD (after now C.timeout)) }
  State.onPeer { r.1 with wants := r.1.wants.set w z } (x.offer k).peer
    fun y => { y with turned := if second then (y.turned.1, s₁.step) else (s₁.step, y.turned.2) }

def halfTurn (second : Bool) : State :=
  match (scan s second).first with
  | some (_, w, k) => askInTurn C s now second w k
  | none => s

def takeTurn : State :=
  let s₁ := halfTurn C s now false
  { halfTurn C s₁ now true with
    goals := ((scan s false).met, (scan s₁ true).met)
    turn := if (scan s false).fresh ∨ (scan s₁ true).fresh then some (after now C.timeout) else none }

/-! ## Time -/

/-- All that a tick does before it answers asks. -/
def search : State :=
  let (parked, s₁) := parkDue C (if due s now = [] then s else markLate C s now) now
  let s₂ := (due s₁ now).foldl (pursue C · now) s₁
  let s₃ := parked.foldl (fun t w => if better C t now w = none then pursue C t now w else t) s₂
  let s₄ := if s₃.turn.any (· ≤ now) then takeTurn C s₃ now else s₃
  expire C (if s₄.replay.any (· ≤ now) then replay s₄ else s₄) now

def tick : State := serve C (search C s now) now

/-- When a tick has work next. -/
def wake : Option ℕ :=
  (s.replay.toList ++ s.turn.toList ++ s.wants.filterMap (·.due) ++ s.waiting.map fun x => max x.ready s.freeAt).min?

/-- The bytes of certificates, votes and peers' announcements that are held. -/
def stored : ℕ :=
  min ((s.kept.map (·.held)).sum + (s.peers.flatMap (·.votes.map (·.message.length))).sum +
    (s.wants.flatMap (·.offers.map fun o => o.subject.length + o.frame.length)).sum) top

end Refine.ChainRelay.Spec
