import Refine.ChainStreams.Spec
/-! # What the streams keep, and what their runs show

Good is the invariant of a state. A property speaks of a run that is cut in two. Statement.lean claims each of them of
the runs of the translated code. -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)

/-! ## What each state keeps -/
/-- B bounds all bounds that the stream was given. -/
structure Stream.Good (B : ℕ) (s : Stream) : Prop where
  most : s.most ≤ B
  held : chunk ∣ s.held.length ∧ s.held.length ≤ B ∧ s.held.length ≤ s.asked
  asked : chunk ∣ s.asked ∧ s.asked ≤ B + 255 * chunk ∧ s.again.1 ≤ s.asked ∧ s.again.2 ≤ s.asked
  upTo : ∀ e ∈ s.upTo, chunk ∣ e ∧ s.held.length < e ∧ e ≤ s.asked
  ahead : Rises s.ahead ∧ ∀ x ∈ s.ahead,
    chunk ∣ x.1 ∧ s.held.length < x.1 ∧ x.1 < s.asked ∧ x.2.2.length ≤ chunk ∧ x.1 + x.2.2.length ≤ B
  done : s.done → s.held = [] ∧ s.ahead = [] ∧ s.upTo = none
structure Lane.Good (B now : ℕ) (l : Lane) : Prop where
  streams : Rises l.streams ∧ ∀ x ∈ l.streams, x.2.Good B
  stale : Rises l.stale ∧ ∀ x ∈ l.stale, 1 ≤ x.2.2.1
  times : l.heard ≤ now ∧ 4 ≤ l.wait ∧ l.wait ≤ 256
  since : ∀ x ∈ l.streams, x.2.since ≤ l.heard
  came : l.came ≤ now
  ended : l.ended ≤ now
/-- The lanes, streams, marks of what was served and debts. -/
def Streams.entries {P : Type} (s : Streams P) : ℕ :=
  s.lanes.length + (s.lanes.map (·.2.streams.length)).sum + s.served.length + s.spent.length
structure Streams.Good {P : Type} [LinearOrder P] (B : ℕ) (s : Streams P) : Prop where
  lanes : Rises s.lanes ∧ ∀ x ∈ s.lanes, x.2.Good B s.ticks
  maps : Rises s.served ∧ Rises s.spent ∧ Rises s.busy
  spent : ∀ x ∈ s.spent, x.2 ≤ s.earned + saved
  window : chunk ≤ s.window ∧ s.window ≤ 255 * chunk
/-- The counts lie below their caps. -/
def Streams.Room {P : Type} (B : ℕ) (s : Streams P) : Prop :=
  B < 2 ^ 32 ∧ s.ticks < 2 ^ 40 ∧ s.entries < 2 ^ 60 ∧ ∀ x ∈ s.lanes, x.2.stale.length ≤ 2 ^ 60

/-! ## Calls -/
inductive Call (P : Type)
  | keep (wanted : Wanted P)
  | tick
  | take (peer : P) (n : Name) (total place : ℕ) (bytes : Bytes)
  | serve (peer : P) (n : Name) (data : Bytes) (asked : Asked)
  | forget (held : Name → Bool)
  | renew (n : Name)
  | close
/-- The messages to peers, and a whole stream. -/
abbrev Out (P : Type) := List (P × Message) × Option Bytes

section
variable {P : Type} [LinearOrder P]
def step (s : Streams P) : Call P → Streams P × Out P
  | .keep w => ((s.keep w).1, (s.keep w).2, none)
  | .tick => (s.tick.1, s.tick.2, none)
  | .take p n total place b => let r := s.take p n total place b; (r.1, r.2.1.map (p, ·), r.2.2)
  | .serve p n d a => ((s.serve p n d a).1, (s.serve p n d a).2.map (p, ·), none)
  | .forget held => (s.forget held, [], none)
  | .renew n => (s.renew n, [], none)
  | .close => (s.close, [], none)
/-- The last state, and each call with what it gave. -/
def run (s : Streams P) : List (Call P) → Streams P × List (Call P × Out P)
  | [] => (s, [])
  | c :: cs => ((run (step s c).1 cs).1, (c, (step s c).2) :: (run (step s c).1 cs).2)
/-- What a caller ensures. -/
def Call.Fits (B : ℕ) : Call P → Prop
  | .keep w => Rises w ∧ w.length < 2 ^ 60 ∧ ∀ x ∈ w, x.2.2 ≤ B
  | .take _ _ _ place b => place < 2 ^ 32 ∧ b.length ≤ chunk
  | .serve _ _ d _ => d.length < 2 ^ 32
  | _ => True
/-- The entries that a call can add. -/
def Call.adds : Call P → ℕ | .keep w => 2 * w.length | .serve .. => 2 | _ => 0
def Call.isTick : Call P → Bool | .tick => true | _ => false

end

/-- Calls that fit, with fewer than 2^40 ticks and 2^60 entries in all. -/
def Fit {P : Type} [LinearOrder P] (B : ℕ) (cs : List (Call P)) : Prop :=
  B < 2 ^ 32 ∧ (∀ x ∈ cs, x.Fits B) ∧ cs.countP (·.isTick) < 2 ^ 40 ∧ (cs.map (·.adds)).sum < 2 ^ 60

/-- A property of the bound B, the state s after some first calls, the calls that follow with what each gave, and the
last state. -/
abbrev Property := ∀ (P : Type) [LinearOrder P], ℕ → Streams P → List (Call P × Out P) → Streams P → Prop

/-- The run is the specification's. -/
def Agrees : Property := fun _ _ _ s log t => run s (log.map (·.1)) = (t, log)

/-- The stream of a name from a peer. -/
def Streams.stream {P : Type} [LinearOrder P] (s : Streams P) (p : P) (n : Name) : Option Stream :=
  (look s.lanes (toLex (p, n.lane))).bind (look ·.streams n)

/-- The call is a chunk from p for the stream n, marked as a repeat or not. -/
def Call.Feeds {P : Type} (p : P) (n : Name) : Call P → Prop
  | .take q m .. => q = p ∧ m.as (m.kind % 128) = n
  | _ => False
/-- The bytes that a stream holds, in place and behind a gap. -/
def Stream.stored (z : Stream) : ℕ := z.held.length + (z.ahead.map (·.2.2.length)).sum

/-- **What a stream holds.** Whatever peers send, a stream holds no more bytes than it counts as asked for and than the largest bound
that it was given, a whole stream lies within the bound in force, and waits stay between 4 and 256 ticks. -/
def Bounded : Property := fun _ _ B s log t =>
  (∀ x ∈ t.lanes, 4 ≤ x.2.wait ∧ x.2.wait ≤ 256 ∧ ∀ y ∈ x.2.streams, y.2.stored ≤ min B y.2.asked) ∧
  (∀ p n b, s.stream p n = none → (∀ x ∈ log, ∀ w, x.1 = .keep w → ∀ y ∈ look w (toLex (p, n)), y.2 ≤ b) →
    ∀ z ∈ t.stream p n, z.stored ≤ b) ∧
  ∀ x ∈ log.head?, ∀ p n, x.1.Feeds p n → ∀ w ∈ x.2.2, ∃ z ∈ s.stream p n, w.length ≤ z.most

/-- **Few marks.** A lane never has more than 1,024 marks. -/
def Marked : Property := fun _ _ _ s _ t =>
  (∀ x ∈ s.lanes, x.2.stale.length ≤ 1024) → ∀ x ∈ t.lanes, x.2.stale.length ≤ 1024

/-- No call of keep raises the bound of a stream that is kept in the lane k of the peer p. -/
def NoRaise {P : Type} [LinearOrder P] (p : P) (k : ℕ) (s : Streams P) : List (Call P) → Prop
  | [] => True
  | x :: xs => (∀ w, x = .keep w → ∀ n : Name, n.lane = k → ∀ y ∈ look w (toLex (p, n)), ∀ z ∈ s.stream p n, y.2 ≤ z.most) ∧
      NoRaise p k (step s x).1 xs
/-- **One window, as the reader counts it.** The open requests and marks of a lane, each counted up to the bound in
force, stay within 1 MiB from any state in which they lie within it, until a bound in the lane rises. This bounds the count and not the link. Room is freed while chunks may still
come when a gap, the end of a repeat or a wait closes requests, a wait clears marks, a stream ends, a bound falls, a
dropped stream opens again or finds no mark, a late confirmation frees a newer mark, or close drops a lane. A request under the bound 0 takes no room. -/
def Windowed : Property := fun _ _ _ s log t => t.window = 2 ^ 20 ∧ ∀ p k,
  (∀ l ∈ look s.lanes (toLex (p, k)), l.flying ≤ 2 ^ 20) → NoRaise p k s (log.map (·.1)) →
    ∀ l ∈ look t.lanes (toLex (p, k)), l.flying ≤ 2 ^ 20

/-- **Exactly the wanted streams.** After keep, a node has a stream just for each wanted peer and name, with its order
and bound. -/
def Exact : Property := fun _ _ _ _ log t => ∀ w out, log.getLast? = some (.keep w, out) →
  (∀ p n, (t.stream p n).map (fun z => (z.order, z.most)) = look w (toLex (p, n))) ∧
  ∀ x ∈ t.lanes, ∀ y ∈ x.2.streams, (look w (toLex ((ofLex x.1).1, y.1))).isSome

/-- The call sent p a request for chunks of n. -/
def Asks {P : Type} (out : Out P) (p : P) (n : Name) (e : ℕ) : Prop :=
  ∃ a : Asked, (p, Message.want n a) ∈ out.1 ∧ 0 < a.count ∧ a.place + a.count * chunk = e
/-- The lane has an open request or a mark. -/
def Lane.Awaits (l : Lane) : Prop := l.stale ≠ [] ∨ ∃ y ∈ l.streams, y.2.upTo.isSome
/-- **Waits end.** A lane with a stream that lacks bytes has an open request or a mark. After a tick, each open
request has waited for less than 272 ticks, and a lane with a mark has sent, dropped or heard within this time. The wait of a
request starts again only with a request of its stream, or with a chunk, empty or not, under a name of that peer whose
stream or mark was first asked for no later than the tick of this stream's last request. The claim reads the fields
since, sent, heard and came, which Told and Spared tie to messages in part, and Agrees in whole. A mark has no wait of its own. -/
def Awake : Property := fun _ _ _ s log t =>
  ((∀ x ∈ s.lanes, (∃ y ∈ x.2.streams, y.2.done = false) → x.2.Awaits) →
    ∀ x ∈ t.lanes, (∃ y ∈ x.2.streams, y.2.done = false) → x.2.Awaits) ∧
  (∀ out, log.getLast? = some (.tick, out) → ∀ x ∈ t.lanes, (x.2.Awaits → t.ticks < max x.2.heard x.2.came + 272) ∧
    ∀ y ∈ x.2.streams, y.2.upTo.isSome → t.ticks < y.2.since + 272) ∧
  ∀ x, log = [x] → ∀ p n, ∀ y ∈ s.stream p n, ∀ z ∈ t.stream p n, z.since ≠ y.since → (∃ e, Asks x.2 p n e) ∨
    ∃ m, x.1.Feeds p m ∧ ((∃ w ∈ s.stream p m, w.sent.1 ≤ y.sent.2) ∨
      ∃ l ∈ look s.lanes (toLex (p, m.lane)), ∃ k ∈ look l.stale m, k.2.2 ≤ y.sent.2)

/-- **Messages follow the state.** In one call, requests open or grow just by a request to the peer, which starts at the
end of what is held or of the open requests and sets the clocks of its stream and lane. Those that keep or
tick closes are withdrawn unless they open again, and a stream gets a request only if each waiting stream of a lower
order in its lane gets one. -/
def Told : Property := fun _ _ _ s log t => ∀ x, log = [x] → ∀ p n,
  (∀ z ∈ t.stream p n, ∀ e ∈ z.upTo, (∃ y ∈ s.stream p n, y.upTo = some e) ∨ Asks x.2 p n e) ∧
  (∀ a : Asked, (p, .want n a) ∈ x.2.1 → 0 < a.count → a.again ≤ a.count ∧ ∃ l ∈ t.lanes, (ofLex l.1).1 = p ∧
    l.2.heard = t.ticks ∧ ∃ z ∈ look l.2.streams n, z.upTo = some (a.place + a.count * chunk) ∧ z.since = t.ticks ∧
      z.sent.2 = t.ticks ∧ (a.place = z.held.length ∨ ∃ k ∈ look s.lanes l.1, ∃ y ∈ look k.streams n, y.upTo = some a.place)) ∧
  ((x.1.isTick ∨ ∃ w, x.1 = .keep w) → ∀ y ∈ s.stream p n, y.upTo.isSome → (t.stream p n).bind (·.upTo) = none →
    (p, withdrawal n) ∈ x.2.1) ∧
  ∀ l ∈ t.lanes, (ofLex l.1).1 = p → ∀ z ∈ look l.2.streams n, z.waiting → ∀ m, ∀ y ∈ look l.2.streams m, z.order < y.order →
    (∀ l' ∈ t.lanes, (ofLex l'.1).1 = p → (look l'.2.streams m).isSome → l' = l) → (∃ e, Asks x.2 p m e) → ∃ e, Asks x.2 p n e

/-- **What a tick and a drop leave.** A tick leaves the lane as it is, or else ends the wait: it doubles the wait and
sets ended, which no other call moves. A wait ends only if the last end is a whole wait old or oldest is 256 ticks old,
where oldest is the least since of the open requests, which chunks renew, or, with none open, the lane's own count heard. If it
ends, each request whose own wait has ended is withdrawn or repeated from the end of what is held, and with such a request
it ends once the last end is a whole wait old and oldest a wait and 16 ticks. A tick at most extends a request
whose own wait has not ended, clears no mark within a wait of came, and lets at most one chunk of each repeat come again.
Each chunk for the lane sets came, whatever its name and length, and no call lowers it. A stream that keep drops with
open requests sets came too, and gets a mark for their room unless the lane has 1,024 marks. -/
def Spared : Property := fun _ _ _ s log t => ∀ x, log = [x] → ∀ p k, ∀ l ∈ look s.lanes (toLex (p, k)),
  (x.1.isTick → ∃ l' ∈ look t.lanes (toLex (p, k)), (l' = l ∨ l'.wait = min 256 (2 * l.wait) ∧
      l'.ended = t.ticks ∧ (l.ended + l.wait ≤ t.ticks ∨ l.oldest + 256 ≤ t.ticks)) ∧
    ((l' ≠ l ∨ l.ended + l.wait ≤ t.ticks ∧ l.oldest + 16 + l.wait ≤ t.ticks) →
      ∀ y ∈ l.streams, y.2.upTo.isSome → y.2.since + l.wait ≤ t.ticks → l'.ended = t.ticks ∧
        ∃ a, (p, .want y.1 a) ∈ x.2.1 ∧
          (a.count = 0 ∧ (look l'.streams y.1).bind (·.upTo) = none ∨ 0 < a.count ∧ a.place = y.2.held.length)) ∧
    (∀ y ∈ l.streams, ∀ e ∈ y.2.upTo, t.ticks < y.2.since + l.wait →
      ∃ z ∈ look l'.streams y.1, z.misses = y.2.misses ∧ z.repeated = y.2.repeated ∧ z.again = y.2.again ∧
        (z = y.2 ∨ ∃ a : Asked, (p, .want y.1 a) ∈ x.2.1 ∧ a.place = e ∧ z.upTo = some (e + a.count * chunk))) ∧
    (t.ticks < l.came + l.wait → ∀ m ∈ l.stale, ∃ m' ∈ look l'.stale m.1, min m.2.1 (2 ^ 64 - 1) ≤ m'.1) ∧
    ∀ y ∈ l.streams, y.1.lane = k → ∀ a : Asked, (p, .want y.1 a) ∈ x.2.1 → (∀ l₁ ∈ s.lanes, (ofLex l₁.1).1 = p →
      (look l₁.2.streams y.1).isSome → l₁.1 = toLex (p, k)) → a.place < y.2.asked → a.again ≤ 1) ∧
  (¬ x.1.isTick → ∀ l' ∈ look t.lanes (toLex (p, k)), l'.ended = l.ended) ∧
  (∀ l' ∈ look t.lanes (toLex (p, k)), l.came ≤ l'.came) ∧
  (∀ n : Name, x.1.Feeds p n → n.lane = k → ∃ l' ∈ look t.lanes (toLex (p, k)), l'.came = t.ticks) ∧
  ∀ w, x.1 = .keep w → ∀ y ∈ l.streams, look w (toLex (p, y.1)) = none → y.2.upTo.isSome →
    ∃ l' ∈ look t.lanes (toLex (p, k)), l'.came = t.ticks ∧ (1024 ≤ l'.stale.length ∨
      ∃ m' ∈ look l'.stale y.1, min y.2.flying (2 ^ 64 - 1) ≤ m'.1)

/-- What a node keeps for the peer q. -/
def Streams.only {P : Type} [DecidableEq P] (s : Streams P) (q : P) : Streams P :=
  { s with lanes := s.lanes.filter fun x => (ofLex x.1).1 = q, served := s.served.filter fun x => (ofLex x.1).1 = q,
           spent := s.spent.filter (·.1 = q), busy := s.busy.filter (·.1 = q) }
/-- The part of a call that concerns q. -/
def Call.only {P : Type} [DecidableEq P] (q : P) : Call P → Option (Call P)
  | .keep w => some (.keep (w.filter fun x => (ofLex x.1).1 = q))
  | .take p n total place b => if p = q then some (.take p n total place b) else none
  | .serve p n d a => if p = q then some (.serve p n d a) else none
  | x => some x
/-- **No stream waits for another peer.** What a node keeps for q and sends to q is what it would keep and send if no
other peer were wanted, sent a chunk or were served, at the same ticks and with the same calls for q. -/
def Apart : Property := fun _ _ _ s log t => ∀ q,
  run (s.only q) (log.filterMap (·.1.only q)) =
    (t.only q, log.filterMap fun x => (x.1.only q).map (·, x.2.1.filter (·.1 = q), x.2.2))

/-- The chunk is a confirmation, or a chunk of d as serve cuts it. -/
def Call.From {P : Type} (d : Bytes) : Call P → Prop
  | .take _ _ total place b => total = 0 ∨ (total = d.length ∧ b = (d.drop place).take chunk)
  | _ => True
/-- **A whole stream from an honest holder is its piece.** If p has no stream n at first and sends chunks of d alone under
n, in any order, lost or repeated, then each whole stream is d. If also each bound for n admits d, the stream ends only
with d. The empty chunk with which a holder that lacks a block ends its stream is no such chunk. A stream that ended under
a lower bound stays ended when the bound rises, and an empty piece never ends its stream. -/
def Faithful : Property := fun _ _ _ s log t => ∀ p n d, s.stream p n = none → (∀ x ∈ log, x.1.Feeds p n → x.1.From d) →
  (∀ x ∈ log, x.1.Feeds p n → ∀ w ∈ x.2.2, w = d) ∧
  ((∀ x ∈ log, ∀ w, x.1 = .keep w → ∀ y ∈ look w (toLex (p, n)), d.length ≤ y.2) →
    ∀ z ∈ t.stream p n, z.done → ∃ x ∈ log, x.1.Feeds p n ∧ x.2.2 = some d)

/-- **A stream ends once.** While each call of keep wants it, a stream gives at most one whole piece. -/
def Once : Property := fun _ _ _ _ log _ => ∀ p n, (∀ x ∈ log, ∀ w, x.1 = .keep w → (look w (toLex (p, n))).isSome) →
  log.Pairwise fun x y => x.1.Feeds p n → y.1.Feeds p n → x.2.2 = none ∨ y.2.2 = none

/-- Chunk j of a request for d, under the name n. -/
def Asked.chunk (a : Asked) (n : Name) (d : Bytes) (j : ℕ) : Message :=
  .chunk n d.length (a.place + j * Spec.chunk) ((d.drop (a.place + j * Spec.chunk)).take Spec.chunk)
/-- **A holder sends true chunks** to the peer that asked: only chunks of the request, among its first 16, each once, no
more repeats than the request allows, each of these chunks that lies at or above the mark, and the first one below it if
leave and allowance admit it. The name bears no mark. -/
def Serves : Property := fun _ _ _ s log _ => ∀ x ∈ log.head?, ∀ p n d a, x.1 = .serve p n d a → n.kind < 128 →
  ∃ fresh again : List ℕ, (again ++ fresh).Pairwise (· < ·) ∧ again.length ≤ a.again ∧
    x.2.1 = again.map (fun j => (p, a.chunk (n.as (n.kind + 128)) d j)) ++ fresh.map (fun j => (p, a.chunk n d j)) ∧
    (∀ j ∈ again, j < min 16 a.count ∧ a.place + j * chunk < min d.length (s.mark p n)) ∧
    (∀ j, j ∈ fresh ↔ j < min 16 a.count ∧ s.mark p n ≤ a.place + j * chunk ∧ a.place + j * chunk < d.length) ∧
    (0 < a.count → 0 < a.again → a.place < min d.length (s.mark p n) →
      s.debt p + Streams.cost ((d.drop a.place).take chunk) ≤ s.earned + saved → 0 ∈ again)

/-- The places and lengths of the chunks that went to p under the name n. -/
def sent {P : Type} [DecidableEq P] (p : P) (n : Name) (log : List (Call P × Out P)) : List (ℕ × ℕ) :=
  log.flatMap fun x => x.2.1.filterMap fun
    | (q, .chunk m _ place b) => if q = p ∧ m = n then some (place, b.length) else none
    | _ => none
/-- **Each byte once.** Until the stream is renewed or its piece forgotten, the chunks that are not marked as repeats
start at or above the mark and do not overlap. -/
def Fresh : Property := fun _ _ _ s log _ => ∀ p (n : Name), n.kind < 128 →
  (∀ x ∈ log, x.1 ≠ .renew n ∧ ∀ held, x.1 = .forget held → held n.piece) →
  (∀ x ∈ sent p n log, s.mark p n ≤ x.1) ∧ (sent p n log).Pairwise fun x y => x.1 + x.2 ≤ y.1

/-- The cost of the chunks that went to p with the mark of a repeat. -/
def repeats {P : Type} [DecidableEq P] (p : P) (log : List (Call P × Out P)) : ℕ :=
  (log.flatMap fun x => x.2.1.map fun
    | (q, .chunk m _ _ b) => if q = p ∧ 128 ≤ m.kind then Streams.cost b else 0
    | _ => 0).sum
/-- **The allowance.** If names that are served bear no mark, the repeats to a peer cost at most 4 MiB and one chunk for
each tick, in any span of a run. Chunks that are drawn anew after renew or forget are no repeats. -/
def Allowance : Property := fun _ _ _ s log t => (∀ x ∈ log, ∀ p n d a, x.1 = .serve p n d a → n.kind < 128) →
  ∀ p, repeats p log ≤ 2 ^ 22 + (t.ticks - s.ticks) * 2 ^ 16

/-- Each top holds at most f shards, of distinct parties, and each was given under that top. The number of tops is free. -/
def Filed {S : Type} (f : ℕ) (given : Bytes → ℕ × S → Prop) (all : List (Bytes × List (ℕ × S))) : Prop :=
  Rises all ∧ ∀ x ∈ all, Rises x.2 ∧ x.2.length ≤ f ∧ ∀ y ∈ x.2, given x.1 y

end Refine.ChainStreams.Spec
