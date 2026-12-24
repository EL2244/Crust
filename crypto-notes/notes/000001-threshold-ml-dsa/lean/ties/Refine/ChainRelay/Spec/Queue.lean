import Refine.ChainRelay.Spec.Runs
/-!
# The holder's queue over many ticks, its pace, and the exact price
-/
namespace Refine.ChainRelay.Spec
variable (C : Conf)

def Event.time : Event → Option ℕ
  | .broadcast t _ | .vote t _ _ | .receive t _ _ | .block t _ _ | .unplayed t _ _ | .tick t => some t
  | .counts => none
/-- The event comes when the ask x is due, and an ask of the same peer for the same digest comes later than that. -/
def Event.after (x : Waiting) (e : Event) : Prop :=
  ∀ now ∈ e.time, x.ready ≤ now ∧ ∀ salt held, e.brings C x.peer = some (.ask x.digest salt held) → x.ready < now
/-- All turns of a run, oldest first. A turn takes one ask, and sends a Fill or a refusal. -/
def turns (events : List Event) : List Turn := (List.range events.length).flatMap (turnsAt C events)
/-- The Fills that these turns send to p. -/
def fills (l : List Turn) (p : ℕ) : ℕ := l.countP fun t => t.ask.peer = p ∧ (t.bill C).isSome

/-- A waiting ask stays through an event, unless a turn takes it, its peer is blocked, its peer announces, for any epoch, a slot that
covers it, or its peer asks again while all of its places are taken. -/
def Leaves (events : List Event) : Prop :=
  ∀ l, ∀ e ∈ events[l]?, ∀ x ∈ (before C events l).waiting, x ∈ (before C events (l + 1)).waiting ∨
    (∃ t ∈ turnsAt C events l, t.ask = x) ∨ (∃ now, e = .block now x.peer true) ∨
    (∃ slot, e.names C x.peer slot ∧ slot.covers x.slot) ∨
    ((e.brings C x.peer).any (·.isAsk) ∧ C.waiting ≤ (before C events l).waiting.countP (·.peer = x.peer))

/-- **The wait in the queue**, counted in answers. Let the ask x be due at the turn t and still wait at a later turn
u, which may be its own, in the same tick or another. Let the clock not step back below the time at which x fell due,
and let its peer not ask for the digest again at that very time. From t up to u its peer has fewer turns than it has
places, and no peer outside the committee has a turn if x is a validator's. Unless the count of cycles has run out,
each other peer of its kind is sent at most two Fills more than the peer of x, so at most one more than a peer has
places, and for a validator's ask this bounds the sum. -/
def Queued (events : List Event) : Prop :=
  ∀ a t b u d, turns C events = a ++ t :: b ++ u :: d → ∀ x ∈ t.state.waiting, x.ready ≤ t.now → x ∈ u.state.waiting →
    (∀ l, t.event < l → l ≤ u.event → ∀ e ∈ events[l]?, e.after C x) →
    (t :: b).countP (·.ask.peer = x.peer) < C.waiting ∧ (x.peer < C.n → ∀ v ∈ t :: b ++ [u], v.ask.peer < C.n) ∧
    (cycleOf C u.state x.peer + 1 < top →
      (∀ p, (p < C.n ↔ x.peer < C.n) → fills C (t :: b) p ≤ fills C (t :: b) x.peer + 2 ∧
        fills C (t :: b) p ≤ C.waiting + 1) ∧
      (x.peer < C.n → (t :: b).countP (fun v => (v.bill C).isSome) ≤ C.n * (C.waiting + 1)))

/-- The time that a Fill takes at a rate in bytes a second, and the sum over the Fills of some turns. -/
def Bill.span (rate : ℕ) (b : Bill) : ℕ := min (b.message.length * 10 ^ 9) top / rate
def spans (rate : ℕ) (l : List Turn) : ℕ := ((l.filterMap (·.bill C)).map (·.span rate)).sum

/-- **The pace.** With a rate, a turn comes no sooner after an earlier Fill than this Fill and all since take at the
rate, less 2 ms. -/
def Paced (events : List Event) : Prop :=
  ∀ rate ∈ C.rate, ∀ a t b u d, turns C events = a ++ t :: b ++ u :: d → (t.bill C).isSome →
    after (t.now - slack) (spans C rate (t :: b)) ≤ u.now

/-- **No ask is held back beyond the pace.** Let an ask be due at the time now, and let each earlier Fill have had its
time at the rate by then. The relay names a time to wake that is no later, and a tick at this time has a turn. A tick
leaves a due ask waiting only while the time of some Fill still runs, so with no rate it leaves none. -/
def Served (events : List Event) : Prop :=
  (∀ l ≤ events.length, ∀ x ∈ (before C events l).waiting, ∀ now, x.ready ≤ now →
    (∀ i < l, ∀ t ∈ turnsAt C events i, ∀ rate ∈ C.rate, ∀ b ∈ t.bill C, after t.now (b.span rate) ≤ now) →
    (∃ w ∈ wake (before C events l), w ≤ now) ∧ (events[l]? = some (.tick now) → turnsAt C events l ≠ [])) ∧
  ∀ l now, events[l]? = some (.tick now) → ∀ x ∈ (before C events (l + 1)).waiting, x.ready ≤ now →
    ∃ i ≤ l, ∃ t ∈ turnsAt C events i, ∃ rate ∈ C.rate, ∃ b ∈ t.bill C, now < after t.now (b.span rate)

/-- **The price**, exactly. Take a turn and its certificate, and let event j be the last that found the message not
kept. The price is the number of validators other than the asker whose offers for the slot stood at j or whose
announcements were counted since, less f. The certificate is its message as the engine sent it at k.first, cut into parts,
so its length is one of those that Priced bounds. -/
def Exact (events : List Event) : Prop :=
  ∀ i, ∀ t ∈ turnsAt C events i, ∀ k ∈ keptFor t.state t.ask,
    (∀ j < i, (∀ y ∈ (before C events j).kept, y.message ≠ k.message) →
      (∀ l, j < l → l ≤ i → ∃ y ∈ (before C events l).kept, y.message = k.message) →
      price C k t.ask.peer = ((List.range C.n).countP fun q => q ≠ t.ask.peer ∧
        (q ∈ announcers (before C events j) k.slot ∨ (List.range' (j + 1) (i - (j + 1))).any fun l =>
          events[l]?.any (·.counted C (before C events l) q k.slot))) - C.faults) ∧
    ∃ k', Sent C events k.first k.message k' ∧ k'.parts = k.parts ∧ k'.length = k.length

def Queues (events : List Event) : Prop :=
  Leaves C events ∧ Queued C events ∧ Paced C events ∧ Served C events ∧ Exact C events

end Refine.ChainRelay.Spec
