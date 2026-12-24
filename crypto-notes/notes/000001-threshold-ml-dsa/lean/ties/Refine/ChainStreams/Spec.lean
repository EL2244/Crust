import Common.Basic
import Mathlib.Data.List.Lex
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
/-! # The streams of prepared lists, as functions on numbers and bytes

This file writes the paragraph on streams of specs/simplex-prepared.md, section 5, as a machine with no input or output.
A reader keeps streams in lanes, one lane for each peer and window. A holder keeps what each peer has drawn. Time goes in
ticks. A map is the list of its entries, with rising keys. -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)

/-! ## Maps -/
section
variable {K V : Type} [LinearOrder K]
def look (m : List (K × V)) (k : K) : Option V := (m.find? (·.1 = k)).map (·.2)
def erase (m : List (K × V)) (k : K) : List (K × V) := m.filter (·.1 ≠ k)
def put (m : List (K × V)) (k : K) (v : V) : List (K × V) := m.filter (·.1 < k) ++ (k, v) :: m.filter (k < ·.1)
def Rises (m : List (K × V)) : Prop := m.Pairwise (·.1 < ·.1)
end

/-! ## Names, requests and messages -/
/-- The bytes of a chunk, the ticks in which a peer earns a window of repeats, and the bytes that it can save up. -/
def chunk : ℕ := 65536
def refill : ℕ := 16
def saved : ℕ := 64 * chunk
/-- The chunks that hold n bytes. -/
def chunks (n : ℕ) : ℕ := (n + chunk - 1) / chunk

/-- A kind and a digest. In a kind, 8 names a fragment and 128 marks a chunk that is sent again. -/
abbrev Name := ℕ ×ₗ Bytes
def Name.kind (n : Name) : ℕ := (ofLex n).1
def Name.as (n : Name) (kind : ℕ) : Name := toLex (kind, (ofLex n).2)
/-- The piece of which n may name a fragment. -/
def Name.piece (n : Name) : Name := n.as (n.kind &&& 247)
/-- Heads, parts and bundles share a window, and each later kind has its own. -/
def Name.lane (n : Name) : ℕ := max n.piece.kind 2

/-- The place, the chunks, and how many of them may come again. -/
structure Asked where
  place : ℕ
  count : ℕ
  again : ℕ
  deriving DecidableEq

inductive Message
  | want (n : Name) (asked : Asked)
  | chunk (n : Name) (total place : ℕ) (bytes : Bytes)
  deriving DecidableEq
/-- A request for no chunk withdraws the open ones. -/
def withdrawal (n : Name) : Message := .want n ⟨0, 0, 0⟩

/-! ## One stream -/
structure Stream where
  order : ℕ := 0
  most : ℕ := 0
  held : Bytes := []
  /-- Chunks behind a gap, by place, with the length that they name. -/
  ahead : List (ℕ × ℕ × Bytes) := []
  /-- The end of the open requests. -/
  upTo : Option ℕ := none
  repeated : Option ℕ := none
  /-- The end of the last repeat, and of all that was asked for before it. -/
  again : ℕ × ℕ := (0, 0)
  asked : ℕ := 0
  /-- The ticks of the first request and of the last one. -/
  sent : ℕ × ℕ := (0, 0)
  /-- The tick from which the open requests wait. -/
  since : ℕ := 0
  misses : ℕ := 0
  /-- The tick of the last request that let chunks come again. -/
  leave : ℕ := 0
  /-- The requests closed beside those of a stream whose leave is older. -/
  yields : Bool := false
  done : Bool := false

namespace Stream
/-- The bytes from the end of what is held to the end of the open requests. -/
def flying (s : Stream) : ℕ := match s.upTo with | some e => min e s.most - s.held.length | none => 0
def waiting (s : Stream) : Bool := !s.done && s.upTo.all (· < s.most)

/-- The next request, if the rest or one chunk fits the room, with the room and the repeats that are left. A request
from the end of all earlier ones lets each chunk come again, a repeat lets again bytes come again, and an extension inside
what was asked before lets none. A repeat that yields lets none if it would use up again. -/
def ask (s : Stream) (now room again : ℕ) : Option (Stream × Asked × ℕ × ℕ) :=
  let place := s.upTo.getD s.held.length
  let rest := s.most - place
  let count := if rest ≤ room then max (chunks rest) 1 else room / chunk
  let repeats := place < s.asked ∧ s.upTo = none
  let twice := if repeats then (if s.yields ∧ again ≤ rest then 0 else min count (chunks again))
    else if place < s.asked then 0 else count
  if count = 0 then none else
    some ({ s with upTo := some (place + count * chunk), asked := max s.asked (place + count * chunk),
                   sent := (if s.asked = 0 then now else s.sent.1, now), since := now,
                   leave := if 0 < twice then now else s.leave, yields := false,
                   again := if repeats then (place + twice * chunk, s.asked) else s.again },
      ⟨place, count, twice⟩, room - min rest (count * chunk), if repeats then again - min rest (twice * chunk) else again)

/-- A chunk of a stream that was first asked for at the tick first has come. A later request may stand behind it. -/
def renew (s : Stream) (first now : ℕ) : Stream := if first ≤ s.sent.2 then { s with since := now } else s

/-- Adds the chunk that is next in place, and then the chunks that waited for it. A chunk above the bound, past its own
length, or short before the end, ends the stream with nothing. -/
def append (s : Stream) (total : ℕ) (bytes : Bytes) (ahead : List (ℕ × ℕ × Bytes)) : Stream × Option Bytes :=
  let held := s.held ++ bytes
  if s.most < total ∨ total < held.length ∨ (held.length < total ∧ bytes.length < chunk) then
    ({ s with done := true, held := [], ahead }, none)
  else if held.length = total then ({ s with done := true, held := [], misses := 0, ahead }, some held)
  else match ahead with
    | (place, total', bytes') :: later =>
      if place = held.length then append { s with held, misses := 0 } total' bytes' later
      else ({ s with held, misses := 0, ahead }, none)
    | [] => ({ s with held, misses := 0, ahead }, none)

/-- A gap shows a loss unless its repeat may be on its way behind this chunk, and so does the end of a repeat while older
bytes are missing. how.1 says that the chunk is marked as a repeat, and how.2 that it may be old, since a withdrawal under
its name is not confirmed. The first old chunk after a stream opens again still draws one repeat. -/
def Lost (s : Stream) (how : Bool × Bool) (total place : ℕ) : Prop :=
  (how.1 ∧ place < min s.again.1 total ∧ min s.again.1 total ≤ place + chunk ∧ s.held.length < s.again.2) ∨
  (s.ahead ≠ [] ∧ ¬ (s.repeated.isSome ∧ s.held.length < s.again.1 ∧ (how.2 ∨ place < s.again.2)))
instance (s : Stream) (m t p) : Decidable (s.Lost m t p) := by unfold Lost; infer_instance

/-- Closes the requests that have ended or lost chunks, and gives the bytes that may come again. -/
def judge (s : Stream) (how : Bool × Bool) (total place : ℕ) : Stream × ℕ :=
  if s.done then ({ s with ahead := [], upTo := none }, chunk)
  else if s.Lost how total place then
    ({ s with repeated := some s.held.length, upTo := none }, (s.ahead.head?.map (·.1)).getD s.again.2 - s.held.length)
  else ({ s with upTo := s.upTo.filter (s.held.length < ·) }, chunk)

/-- A chunk below the end of the requests: it waits if it lies behind a gap, in place and within the bound. -/
def take (s : Stream) (how : Bool × Bool) (total place : ℕ) (bytes : Bytes) : Stream × ℕ × Option Bytes :=
  let (s, whole) :=
    if place = s.held.length then s.append total bytes s.ahead
    else if s.held.length < place ∧ chunk ∣ place ∧ place + bytes.length ≤ s.most then
      ({ s with ahead := put s.ahead place (total, bytes) }, none)
    else (s, none)
  ((s.judge how total place).1, (s.judge how total place).2, whole)
end Stream

/-! ## The streams from one peer that share a window -/
structure Lane where
  streams : List (Name × Stream) := []
  /-- The marks: for each withdrawn stream, the bytes that may be on their way, the confirmations that are due and the
  tick of its first request. -/
  stale : List (Name × ℕ × ℕ × ℕ) := []
  heard : ℕ := 0
  /-- The tick of the last chunk, or of the last drop of a stream with open requests. -/
  came : ℕ := 0
  wait : ℕ := 4
  /-- The tick at which a wait last ended. -/
  ended : ℕ := 0

namespace Lane
def flying (l : Lane) : ℕ := (l.streams.map (·.2.flying)).sum + (l.stale.map (·.2.1)).sum
/-- The waiting streams: lower orders first, then those with fewer misses, then by name. -/
def waiting (l : Lane) : List Name :=
  (((l.streams.filter (·.2.waiting)).map fun x => toLex (toLex (x.2.order, x.2.misses), x.1)).insertionSort (· ≤ ·)).map
    fun x => (ofLex x).2

/-- Requests for these streams in turn, until one finds no room. -/
def askAll (now : ℕ) : List Name → Lane → ℕ → ℕ → Lane × List Message
  | [], l, _, _ => (l, [])
  | n :: names, l, room, again =>
    match (look l.streams n).bind (·.ask now room again) with
    | none => (l, [])
    | some (s, asked, room, again) =>
      let r := askAll now names { l with streams := put l.streams n s, heard := now } room again
      (r.1, .want n asked :: r.2)
def fill (l : Lane) (now window again : ℕ) : Lane × List Message := askAll now l.waiting l (window - l.flying) again

/-- A withdrawn stream keeps the room of its open requests by a mark (none if it made way), while the lane has fewer than 1,024 marks or one of its name. The counts
stop at the greatest value of their words. -/
def addMark (stale : List (Name × ℕ × ℕ × ℕ)) (x : Name × Stream) : List (Name × ℕ × ℕ × ℕ) :=
  let old := (look stale x.1).getD (0, 0, x.2.sent.1)
  if stale.length < 1024 ∨ (look stale x.1).isSome then
    put stale x.1 (min (old.1 + x.2.flying) (2 ^ 64 - 1), min (old.2.1 + 1) (2 ^ 32 - 1), old.2.2) else stale

/-- Drops the streams that are not wanted. Those with open requests are withdrawn. -/
def prune (l : Lane) (now : ℕ) (wanted : Name → Bool) : Lane × List Message :=
  let dropped := l.streams.filter fun x => !wanted x.1 && x.2.upTo.isSome
  ({ l with streams := l.streams.filter (wanted ·.1), stale := dropped.foldl addMark l.stale,
            came := if dropped = [] then l.came else now }, dropped.map (withdrawal ·.1))

def want (l : Lane) (n : Name) (order most : ℕ) : Lane :=
  { l with streams := put l.streams n { (look l.streams n).getD {} with order, most } }

/-- The tick from which the wait runs: the least since of the open requests, which chunks renew, or, with none open, heard,
which each request sets and each chunk that a stream takes or that comes under a mark. -/
def oldest (l : Lane) : ℕ := ((l.streams.filter (·.2.upTo.isSome)).map (·.2.since)).foldl min l.heard

/-- The tick at which the wait ends. It runs from oldest, or from the peer's last chunk in any lane (busy) if this came up
to 16 ticks later. A whole wait lies between two ends, unless oldest is 256 ticks old. -/
def ends (l : Lane) (busy : ℕ) : ℕ :=
  max (max l.oldest (min busy (l.oldest + refill)) + l.wait) (min (l.ended + l.wait) (l.oldest + 256))

/-- The oldest leave among the streams whose wait has ended. -/
def least (l : Lane) (now : ℕ) : ℕ :=
  ((l.streams.filter fun x => x.2.upTo.isSome && x.2.since + l.wait ≤ now).map (·.2.leave)).foldl min (2 ^ 64 - 1)

/-- At the end of the wait, the requests whose own wait has ended close, and all but those with the oldest leave yield.
The marks go if came is a wait old, the lane's one wait doubles, and the window fills again with one chunk of repeats.
Streams that made way are withdrawn. -/
def tick (l : Lane) (now window busy : ℕ) : Lane × List Message :=
  let due (s : Stream) : Bool := s.upTo.isSome && s.since + l.wait ≤ now
  let missed := (l.streams.filter (due ·.2)).map (·.1)
  let stale := if l.came + l.wait ≤ now then [] else l.stale
  if now < l.ends busy ∨ (missed = [] ∧ stale.length = l.stale.length) then (l, []) else
    let close (s : Stream) := if due s then
      { s with upTo := none, misses := min (s.misses + 1) (2 ^ 32 - 1), yields := l.least now < s.leave } else s
    let r := fill { l with streams := l.streams.map fun x => (x.1, close x.2), stale,
                           wait := min 256 (2 * l.wait), ended := now } now window chunk
    let gaveWay := missed.filterMap fun n => ((look r.1.streams n).filter (·.upTo.isNone)).map (n, ·)
    ({ r.1 with stale := gaveWay.foldl addMark r.1.stale }, gaveWay.map (withdrawal ·.1) ++ r.2)

def renew (l : Lane) (first now : ℕ) : Lane :=
  { l with heard := now, streams := l.streams.map fun x => (x.1, x.2.renew first now) }

/-- Each chunk sets came. One under the name of a mark frees its bytes, and one that names the length 0 is a
confirmation. The mark goes with the last confirmation, or with the last byte that it counts if the stream has not opened again. -/
def note (l : Lane) (now : ℕ) (n : Name) (total len : ℕ) : Lane × Bool :=
  match look l.stale n with
  | none => ({ l with came := now }, false)
  | some (bytes, words, first) =>
    let left := (bytes - len, if total = 0 then words - 1 else words, first)
    let gone : Bool := if total = 0 then left.2.1 = 0 else 0 < bytes ∧ left.1 = 0 ∧ look l.streams n = none
    ({ l.renew first now with came := now, stale := if gone then erase l.stale n else put l.stale n left }, gone)

/-- A chunk. It is taken if it starts below the end of all requests so far, and one in place sets the wait by the time since the last word. -/
def take (l : Lane) (now window : ℕ) (n : Name) (marked : Bool) (total place : ℕ) (bytes : Bytes) :
    Lane × List Message × Option Bytes :=
  let (l', freed) := l.note now n total bytes.length
  let filled (x : Lane) (again : ℕ) (whole : Option Bytes) := ((x.fill now window again).1, (x.fill now window again).2, whole)
  if total = 0 then (if freed then filled l' chunk none else (l', [], none)) else
    match look l'.streams n with
    | none => filled l' chunk none
    | some s =>
      if s.done ∨ s.asked ≤ place then (l', [], none) else
        let wait := if place = s.held.length then min (max (4 + 2 * (now - l.heard)) (l'.wait * 3 / 4)) 256 else l'.wait
        let r := (s.renew s.sent.1 now).take (marked, (look l'.stale n).isSome) total place bytes
        let l'' := l'.renew s.sent.1 now
        filled { l'' with streams := put l''.streams n r.1, wait } r.2.1 r.2.2
end Lane

/-! ## Requests that wait at a holder -/
/-- A request that goes on where a waiting one ends joins it. -/
def join (waiting : Option Asked) (new : Asked) : Asked :=
  match waiting with
  | some w => if 0 < new.count ∧ w.place + w.count * chunk = new.place then
      ⟨w.place, min (w.count + new.count) 255, min (w.again + new.again) 255⟩ else new
  | none => new
/-- What waits after a request: all of it if it drew nothing, and else an earlier one that it continues, if that one
may still draw repeats. -/
def waits (waiting : Option Asked) (new : Asked) (drew : Bool) : Option Asked :=
  if drew then waiting.filter fun w => join waiting new ≠ new ∧ 0 < w.again else some (join waiting new)

/-! ## All streams of a node -/
structure Streams (P : Type) where
  lanes : List ((P ×ₗ ℕ) × Lane) := []
  /-- The end of what each peer has drawn of each stream. -/
  served : List ((P ×ₗ Name) × ℕ) := []
  /-- The bytes of repeats that each peer has drawn, or has let lapse. -/
  spent : List (P × ℕ) := []
  busy : List (P × ℕ) := []
  ticks : ℕ := 0
  window : ℕ := 16 * chunk

/-- The streams that a node needs, each with its order and its bound. -/
abbrev Wanted (P : Type) := List ((P ×ₗ Name) × ℕ × ℕ)

namespace Streams
variable {P : Type} [LinearOrder P] (s : Streams P)

/-- One step in each lane, with the messages to each peer in the order of the lanes. -/
def each (f : P → Lane → Lane × List Message) : Streams P × List (P × Message) :=
  ({ s with lanes := s.lanes.map fun x => (x.1, (f (ofLex x.1).1 x.2).1) },
    s.lanes.flatMap fun x => (f (ofLex x.1).1 x.2).2.map ((ofLex x.1).1, ·))

def want (x : (P ×ₗ Name) × ℕ × ℕ) : Streams P :=
  let key := toLex ((ofLex x.1).1, (ofLex x.1).2.lane)
  { s with lanes := put s.lanes key (((look s.lanes key).getD {}).want (ofLex x.1).2 x.2.1 x.2.2) }

/-- Keeps exactly the wanted streams: withdrawals first, then requests. -/
def keep (wanted : Wanted P) : Streams P × List (P × Message) :=
  let pruned := s.each fun p l => l.prune s.ticks fun n => (look wanted (toLex (p, n))).isSome
  let filled := (wanted.foldl want pruned.1).each fun _ l => l.fill s.ticks s.window chunk
  (filled.1, pruned.2 ++ filled.2)

def tick : Streams P × List (P × Message) :=
  { s with ticks := s.ticks + 1 }.each fun p l => l.tick (s.ticks + 1) s.window ((look s.busy p).getD 0)

def take (p : P) (marked : Name) (total place : ℕ) (bytes : Bytes) : Streams P × List Message × Option Bytes :=
  let n := marked.as (marked.kind % 128)
  match look s.lanes (toLex (p, n.lane)) with
  | none => (s, [], none)
  | some l =>
    let r := l.take s.ticks s.window n (128 ≤ marked.kind) total place bytes
    ({ s with lanes := put s.lanes (toLex (p, n.lane)) r.1, busy := put s.busy p s.ticks }, r.2)

def mark (p : P) (n : Name) : ℕ := (look s.served (toLex (p, n))).getD 0
def earned : ℕ := s.ticks * (16 * chunk) / refill
/-- What a peer has spent of its allowance. What it has not saved up lapses. -/
def debt (p : P) : ℕ := max s.earned ((look s.spent p).getD 0)

/-- The request to serve takes in a waiting one only if nothing of that one has been served. -/
def due (p : P) (n : Name) (waiting : Option Asked) (new : Asked) : Asked := join (waiting.filter (s.mark p n ≤ ·.place)) new

/-- A short chunk counts as a kibibyte. -/
def cost (bytes : Bytes) : ℕ := max bytes.length 1024

/-- The chunks of data from a place on, at most left of them, with the mark and the debt after them. A chunk at or above
the mark is fresh. One below it is a repeat, which needs the reader's leave and room under the limit. -/
def draw (n : Name) (data : Bytes) (limit : ℕ) : (left place again mark debt : ℕ) → List Message × ℕ × ℕ
  | 0, _, _, mark, debt => ([], mark, debt)
  | left + 1, place, again, mark, debt =>
    let bytes := (data.drop place).take chunk
    let mark' := max mark (place + bytes.length)
    if data.length ≤ place then ([], mark, debt)
    else if mark ≤ place then
      let r := draw n data limit left (place + chunk) again mark' debt
      (.chunk n data.length place bytes :: r.1, r.2)
    else if 0 < again ∧ debt + cost bytes ≤ limit then
      let r := draw n data limit left (place + chunk) (again - 1) mark' (debt + cost bytes)
      (.chunk (n.as (n.kind ||| 128)) data.length place bytes :: r.1, r.2)
    else draw n data limit left (place + chunk) again mark debt

def serve (p : P) (n : Name) (data : Bytes) (a : Asked) : Streams P × List Message :=
  let r := draw n data (s.earned + saved) (min 16 a.count) a.place a.again (s.mark p n) (s.debt p)
  ({ s with served := put s.served (toLex (p, n)) r.2.1, spent := put s.spent p r.2.2 }, r.1)

def forget (held : Name → Bool) : Streams P := { s with served := s.served.filter fun x => held (ofLex x.1).2.piece }
def renew (n : Name) : Streams P := { s with served := s.served.filter fun x => (ofLex x.1).2 ≠ n }
def close : Streams P :=
  { s with lanes := s.lanes.filter (·.2.streams ≠ []), busy := [], spent := s.spent.filter (s.earned < ·.2) }
end Streams

/-! ## Shards -/
/-- Files party k's shard under its top, and gives the shards of that top once they are more than f. -/
def gather {S : Type} (all : List (Bytes × List (ℕ × S))) (f k : ℕ) (top : Bytes) (shard : S) :
    List (Bytes × List (ℕ × S)) × Option (List (ℕ × S)) :=
  let under := put ((look all top).getD []) k shard
  if f < under.length then (erase all top, some under) else (put all top under, none)

end Refine.ChainStreams.Spec
