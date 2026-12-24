import Refine.Ogive.Statement.Check
import Refine.Ogive.Statement.Circuit
import Refine.Ogive.Statement.Values
/-! # Pools (section 7)

A party's run of a pool and the coordinator's relay. Side 0 is the link with the next place, and side 1 that with the place
before. A run also records the terms τ under which it began, which no step reads. -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
open Fips204 (part)

/-! ## The first request -/
/-- gid, S, J and J', which is 0 among two pairs. -/
structure Order where (form : Form) (gid : Bytes) (set J kits : ℕ)
namespace Order
variable (φ : Fns) (o : Order)
def bytes : Bytes := o.gid ++ le 2 o.set ++ le 2 o.J ++ if o.form = .three then le 2 o.kits else []
def read (form : Form) (b : Bytes) : Step Order := do
  need (b.length = if form = .three then 70 else 68) .malformed
  pure ⟨form, b.take 64, num b 64 2, num b 66 2, if form = .three then num b 68 2 else 0⟩
/-- (P1), but for the key and the own place. -/
def Fits (τ : Terms) : Prop :=
  τ.Serves o.set ∧ 1 ≤ o.J ∧ o.J ≤ 4096 ∧ (o.form = .three → 16 ∣ o.J ∧ 16 ∣ o.kits ∧ o.J ≤ o.kits ∧ o.kits ≤ 4096)
/-- The digest of fresh string number toss of party i, and pid. -/
def digest (i toss : ℕ) (r : Bytes) : Bytes := φ.H o.form "toss" [o.gid, le 2 o.set, le 2 o.J, le 2 o.kits, le 2 i, le 1 toss, r]
def pid (digests strings : Bytes) : Bytes := φ.H o.form "pool" [o.gid, le 2 o.set, le 2 o.J, le 2 o.kits, digests, strings]
/-- The string of each of three places opens its digest of this toss. -/
def Opens (places : List ℕ) (toss : ℕ) (digests strings : Bytes) : Prop :=
  ∀ a < 3, o.digest φ places[a]! toss (part strings (48 * a) 48) = part digests (128 * a + 64 * toss) 64
end Order

/-! ## Links -/
/-- A run from Derive on. For each side it holds seen_G, the own bytes of the open round, the digests of the third party's proof, and
the own final pair with its last point. -/
structure Run where (pid : Bytes) (links : List Link) (wires : Wires) (seen last chains pairs : List Bytes)
namespace Run
variable (φ : Fns) (r : Run) (side round sender : ℕ)
def hide (x : Bytes) : Bytes := xor (r.links[side]!.H φ "pool/pad" [le 2 round, le 2 sender] x.length) x
def mac (x more : Bytes) : Bytes := r.links[side]!.H φ "pool/mac" [le 2 round, le 2 sender, r.seen[side]!, x, more] 32
/-- Hide(x) || Mac, and the test of the MAC at the end of b. -/
def closed (x more : Bytes) : Bytes := r.hide φ side round sender x ++ r.mac φ side round sender (r.hide φ side round sender x) more
def Holds (b more : Bytes) : Prop := r.mac φ side round sender (b.take (b.length - 32)) more = b.drop (b.length - 32)
/-- seen_G after a round, with the bytes of the lower place first. -/
def seenAfter (lower : Prop) (theirs : Bytes) : Bytes :=
  φ.H .three "pool/seen" ([r.seen[side]!, le 2 round] ++ if lower then [r.last[side]!, theirs] else [theirs, r.last[side]!])
end Run

/-! ## A party -/
/-- p is the own place, round the round of the last message, fresh holds r_i and r'_i, and digests the list of Open. -/
structure Making where
  (τ : Terms) (order : Order) (i : ℕ) (places : List ℕ) (p round : ℕ) (fresh digests : Bytes) (run : Option Run)
inductive Made | round (m : Making) (message : Bytes) | kept (pool : Pool)
/-- Toss, on 96 fresh bytes, of which two pairs use the first 48. -/
def Signer.toss (φ : Fns) (s : Signer) (b fresh : Bytes) : Step (Making × Bytes) := do
  let τ := s.g.τ; let o ← Order.read τ.form b; let r := fresh.take 48; let r' := fresh.drop 48
  need (o.gid = s.g.gid ∧ o.Fits τ ∧ has o.set s.i) .refused
  need (r ≠ zeros 48 ∧ (τ.form = .three → r' ≠ zeros 48 ∧ r ≠ r')) .refused
  pure (⟨τ, o, s.i, τ.places o.set, (τ.places o.set).idxOf s.i, 1, fresh, [], none⟩,
    if τ.form = .three then o.digest φ s.i 0 r ++ o.digest φ s.i 1 r' else r)
namespace Making
variable (φ : Fns) (m : Making) (s : Signer) (r : Run) (b : Bytes)
/-- The place and the party on a side. -/
def beside (side : ℕ) : ℕ := (m.p + 1 + side) % 3
def party (side : ℕ) : ℕ := m.places[m.beside side]!
def next (run : Option Run) (message : Bytes) : Made := .round { m with round := m.round + 1, run := run } message
/-- (P3) and (P6): each string opens its digest. A failure is laid to the coordinator, which runs this test before it relays. -/
def opens (toss : ℕ) (strings : Bytes) : Step Unit := need (m.order.Opens φ m.places toss m.digests strings) .coordinator
/-- The bytes of the round from the next place and from the place before enter seen_G. -/
def fold (next before : Bytes) : Run :=
  { r with seen := [r.seenAfter φ 0 m.round (m.p < m.beside 0) next, r.seenAfter φ 1 m.round (m.p < m.beside 1) before],
           last := [[], []] }
/-- The run sends x to the next place and y to the place before. -/
def sends (x y : Bytes) : Made := m.next (some { r with last := [x, y] }) (x ++ y)
def pool (pid toss : Bytes) (links : List Link) (shares : List Pair) (common : Bytes) (kits : List Kit) : Pool :=
  ⟨m.order.gid, m.i, pid, m.order.set, m.places, m.p, toss, links, shares, m.order.J, 0, common, kits, 0, none, zeros 32⟩

/-- Keep among two pairs (P2). -/
def join : Step Made := do
  need (b.length = 4 * 48) .malformed
  need (part b (48 * m.p) 48 = m.fresh.take 48) .coordinator
  let pid := m.order.pid φ [] b
  pure (.kept (m.pool pid pid [s.link φ m.places[m.p ^^^ 1]! pid] [s.scaled] (zeros 32) []))
/-- Open (P2). -/
def «open» : Step Made := do
  need (b.length = 3 * 128) .malformed
  need (part b (128 * m.p) 128 = m.order.digest φ m.i 0 (m.fresh.take 48) ++ m.order.digest φ m.i 1 (m.fresh.drop 48)) .coordinator
  pure ({ m with digests := b }.next none (m.fresh.take 48))
/-- The message of a layer. -/
def send (layer : ℕ) : Made :=
  let W := r.wires
  m.sends { r with wires := W.keep layer 0 (W.terms layer) } (r.hide φ 0 (m.round + 1) m.i (W.terms layer)) []
/-- Derive (P3), with layer 1. -/
def derive : Step Made := do
  need (b.length = 3 * 48) .malformed
  m.opens φ 0 b
  let pid := m.order.pid φ m.digests b
  let links := [s.link φ (m.party 0) pid, s.link φ (m.party 1) pid]
  pure (m.send φ ⟨pid, links, .new φ s.g.τ.row m.p m.order.kits links, [pid, pid], [[], []], [[], []], [[], []]⟩ 1)
/-- Prove. -/
def prove : Made :=
  let W := r.wires
  let x := proveTo φ r.pid m.i W.shape r.links[1]! r.links[0]! (W.factors 1 0) (W.factors 0 1) (W.sent 0) 5
  m.sends r (r.closed φ 0 (m.round + 1) m.i x.1 []) (r.closed φ 1 (m.round + 1) m.i x.2 [])
/-- The layer of the place before, then the next layer or Prove. -/
def layer : Step Made := do
  let n := m.round - 2
  need (b.length = r.wires.len n) .malformed
  let r := m.fold φ { r with wires := r.wires.keep n 1 (r.hide φ 1 m.round (m.party 1) b) } [] b
  pure (if n < r.wires.program.layers then m.send φ r (n + 1) else m.prove φ r)
/-- Swap (P4), on the levels of the place before and the digests of the next place. -/
def swap : Step Made := do
  let W := r.wires; let len := levelsTo W.shape.sum 5; let before := b.take (len + 32); let next := b.drop (len + 32)
  need (b.length = len + 384 + 64) .malformed
  need (r.Holds φ 1 m.round (m.party 1) before [] ∧ r.Holds φ 0 m.round (m.party 0) next []) .nobody
  let x := secondPair φ r.pid (m.party 1) W.shape r.links[1]! (W.factors 1 1) (W.rests 1) (W.sent 1)
    (r.hide φ 1 m.round (m.party 1) (before.take len))
  let chain := r.hide φ 0 m.round (m.party 0) (next.take 384)
  let y := firstPair φ r.pid (m.party 0) W.shape r.links[0]! (W.factors 0 0) (W.rests 0) chain
  let r := m.fold φ { r with chains := [x.1, chain], pairs := [x.2, y] } next before
  pure (m.sends r (r.closed φ 0 (m.round + 1) m.i x.2 x.1) (r.closed φ 1 (m.round + 1) m.i y chain))
/-- Show (P5), on the pairs of both other places. -/
def «show» : Step Made := do
  let before := b.take 128; let next := b.drop 128
  need (b.length = 256) .malformed
  need (r.Holds φ 1 m.round (m.party 1) before r.chains[1]! ∧ r.Holds φ 0 m.round (m.party 0) next r.chains[0]!) .nobody
  need (Accepts (r.hide φ 0 m.round (m.party 0) (next.take 96)) r.pairs[0]! ∧
    Accepts r.pairs[1]! (r.hide φ 1 m.round (m.party 1) (before.take 96))) .nobody
  let r := m.fold φ r next before; let x := m.fresh.drop 48
  pure (m.next (some r) (r.mac φ 0 (m.round + 1) m.i x [] ++ r.mac φ 1 (m.round + 1) m.i x [] ++ x))
/-- Keep (P6), on the MACs of the place before and of the next place, then the three strings. -/
def keep : Step Made := do
  let strings := b.drop 64
  need (b.length = 64 + 3 * 48) .malformed
  need (∀ side < 2, r.mac φ side m.round (m.party side) (part strings (48 * m.beside side) 48) [] = part b (32 * (1 - side)) 32) .nobody
  m.opens φ 1 strings
  pure (.kept (m.pool r.pid (φ.H .three "coins" [r.pid, strings]) r.links
    [s.triple m.order.set (m.party 1), s.triple m.order.set (m.party 0)] (s.common φ r.pid m.order.set) r.wires.kits))
/-- Coin ends on the streams that the step on b draws from: four points at Prove, and five for each of the two proofs at Swap. -/
def Ends : Prop := ∀ r ∈ m.run,
  let n := r.wires.program.layers
  (m.round = n + 2 →
    let W := r.wires.keep n 1 (r.hide φ 1 m.round (m.party 1) b)
    PointsEnd φ r.pid m.i (proveTo φ r.pid m.i W.shape r.links[1]! r.links[0]! (W.factors 1 0) (W.factors 0 1) (W.sent 0) 5).2 4) ∧
  (m.round = n + 3 →
    let W := r.wires; let len := levelsTo W.shape.sum 5
    PointsEnd φ r.pid (m.party 1) (secondPair φ r.pid (m.party 1) W.shape r.links[1]! (W.factors 1 1) (W.rests 1) (W.sent 1)
      (r.hide φ 1 m.round (m.party 1) ((b.take (len + 32)).take len))).1 5 ∧
    PointsEnd φ r.pid (m.party 0) (r.hide φ 0 m.round (m.party 0) ((b.drop (len + 32)).take 384)) 5)
/-- The step on the next request, with the signer s. Layer n travels in round n + 2. -/
def step : Step Made := do
  need (s.g.gid = m.order.gid ∧ s.i = m.i) .refused
  if m.order.form ≠ .three then m.join φ s b else
  match m.run with
  | none => if m.round = 1 then m.open φ b else m.derive φ s b
  | some r =>
    let n := r.wires.program.layers
    if m.round ≤ n + 2 then m.layer φ r b else if m.round = n + 3 then m.swap φ r b
    else if m.round = n + 4 then m.show φ r b else m.keep φ s r b
end Making

/-! ## The coordinator -/
/-- lens lists for each round the bytes of a reply that go to the next place, to the place before and to all. -/
structure PoolRelay where (τ : Terms) (order : Order) (places : List ℕ) (lens : List (ℕ × ℕ × ℕ)) (round : ℕ) (digests pid : Bytes)
namespace PoolRelay
def lengths (ρ : Row) (kits : ℕ) : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 128), (0, 0, 48)] ++ (List.range' 1 ρ.program.layers).map (fun n => (ρ.program.width n * kits / 8, 0, 0)) ++
    [(levelsTo (kits / 16 * ρ.program.slots) 5 + 32, 384 + 32, 0), (128, 128, 0), (32, 32, 48)]
def «begin» (g : Group) (S J kits : ℕ) : Step (PoolRelay × Bytes) := do
  let o : Order := ⟨g.τ.form, g.gid, S, J, kits⟩
  need (o.Fits g.τ ∧ (g.τ.form ≠ .three → kits = 0)) .refused
  pure (⟨g.τ, o, g.τ.places S, if g.τ.form = .three then lengths g.τ.row kits else [(0, 0, 48)], 0, [], zeros 64⟩, o.bytes)
variable (φ : Fns) (y : PoolRelay)
def Finished : Prop := y.round = y.lens.length
/-- The relay keeps the digests, tests both openings and forms pid, on the joined parts for all. -/
def note (all : Bytes) : Step PoolRelay :=
  if y.order.form ≠ .three then .ok { y with pid := y.order.pid φ [] all }
  else if y.round = 0 then .ok { y with digests := all }
  else do
    need (all = [] ∨ y.order.Opens φ y.places (if 1 < y.round then 1 else 0) y.digests all) .nobody
    pure (if y.round = 1 then { y with pid := y.order.pid φ y.digests all } else y)
/-- Each place gets the part from the place before, then the part from the next place, then the parts for all. -/
def step (replies : List Bytes) : Step (PoolRelay × List Bytes) := do
  let n := y.places.length; let (next, before, wide) := y.lens[y.round]!
  need (¬ y.Finished ∧ replies.length = n) .refused
  need (∀ a < n, (replies[a]!).length = next + before + wide) .malformed
  let all := replies.flatMap (·.drop (next + before))
  let y' ← y.note φ all
  pure ({ y' with round := y.round + 1 },
    upTo n fun a => (replies[(a + n - 1) % n]!).take next ++ part replies[(a + 1) % n]! next before ++ all)
def seen : Step Seen := do
  need y.Finished .refused
  pure ⟨y.order.gid, y.pid, y.order.set, y.places, y.order.J, y.order.kits⟩
end PoolRelay

/-! ## The claims -/
variable [ogive.Ext] (φ : Fns)
/-- The next state with its message, or the pool, made under the terms τ. -/
def IsMade (R : making.Making → Making → Prop) (τ : Terms) : making.Made → Made → Prop
  | .Round x v, .round m b => R x m ∧ m.τ = τ ∧ Same v b
  | .Kept x, .kept a => IsPool τ x a
  | _, _ => False
/-- The calls that make a pool, for the relations R on a party's runs and T on the coordinator's. A signer with the gid of a run has
the terms of this run. A refusal of the relay leaves it as it was. -/
structure MakingClaims (R : making.Making → Making → Prop) (T : relay.PoolRelay → PoolRelay → Prop) : Prop where
  toss : ∀ x s (b : Slice U8) fresh, IsSigner x s →
    making.Signer.toss x b fresh ⦃ r => Gave (Sends R) r (s.toss φ (bytes b.val) (bytes fresh.val)) ⦄
  step : ∀ u m x s (b : Slice U8), R u m → IsSigner x s → (s.g.gid = m.order.gid → s.g.τ = m.τ) → m.Ends φ (bytes b.val) →
    making.Making.step u x b ⦃ r => Gave (IsMade R m.τ) r (m.step φ s (bytes b.val)) ⦄
  «begin» : ∀ x g (S J kits : U16), IsGroup x g →
    relay.PoolRelay.begin x S J kits ⦃ r => Gave (Sends T) r (PoolRelay.begin g S.val J.val kits.val) ⦄
  shows : ∀ u y, T u y → relay.PoolRelay.impl.places u ⦃ v => nats v.val = y.places ⦄ ∧
    relay.PoolRelay.finished u ⦃ b => (b = true ↔ y.Finished) ⦄
  round : ∀ u y (v : Slice (alloc.vec.Vec U8)), T u y → relay.PoolRelay.impl.round u v ⦃ r u' =>
    Gave (fun w z => Sames w z.2 ∧ T u' z.1) r (y.step φ (owned v.val)) ∧ (∀ e, r = .Err e → T u' y) ⦄
  seen : ∀ u y, T u y → relay.PoolRelay.seen u ⦃ r => Gave (IsSeen y.τ) r y.seen ⦄
  names : (∀ τ x a, IsPool τ x a → pool.Pool.name x ⦃ v => bytes v.val = a.id ⦄) ∧
    ∀ τ x a, IsSeen τ x a → ogive.seen.Seen.name x ⦃ v => bytes v.val = nameOf a.pid ⦄
/-- Relations exist under which the calls that make a pool compute the specification. -/
def Pools : Prop := ∃ R T, MakingClaims φ R T
end Refine.Ogive
