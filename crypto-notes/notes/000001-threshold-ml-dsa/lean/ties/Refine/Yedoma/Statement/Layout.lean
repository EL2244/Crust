import Refine.Yedoma.Statement.Deal
import Refine.Yedoma.Statement.Items
import Refine.Yedoma.Statement.Pieces
/-! # The program of a batch

Algorithm 5 and section 5 of specs/yedoma.md: the calls that build the program of a batch in their order, the names of what a
party reads or gives, and what follows from the public replies. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Terms Abort)
open _root_.seed_engine.program (Wire Public Place Picks Family)
open Refine.SeedEngine (Matches Words64 bit)
open Common (q)
open profile (Kind)
open Deal (Pool Lines Dealing IsDealing pairs)
open Pieces (latest pieces number)

/-- The lines of a pool that must give c places of nonces, or c digits. -/
def longLines (c : ℕ) : ℕ := upTo ((c + c.sqrt) * q) (7 * 2 ^ 20)
def shortLines (c : ℕ) : ℕ := if c = 0 then 0 else upTo ((c + c.sqrt + 2) * 1021) 960
/-- The lane number that picks a zero. -/
def noLane : ℕ := 2 ^ 32 - 1

/-- The digits for ι or for h: their bits, the lines that give them, whether a lane has one, the opened digits above the bits, the bits
of θ, and the place of each lane in its vector of powers. -/
structure Digits where (bits : ℕ) (picks : Picks) (has : Public) (rest theta : List Public) (place : List ℕ)
/-- The new parts of one kind in one slot, or the low parts of its attempts: the first one and their count, the lines that give
places, the digits, the first lane in the tables, and λ. Slot j of the test of part a has the lane j count + a. -/
structure Lot where (kind : Kind) (first count : ℕ) (places : Option Picks) (digits : List Digits) (start : ℕ) (lambda : Option Wire)
/-- The lines of the rounding, the runs of attempts under leaders (first, count, entries) or the forms of D', and the digits of w₁. -/
structure Rounding where (lines : Lines) (runs : List (ℕ × ℕ × List ℕ)) (opened : List (Wire × Public)) (tops : List (List Wire))
/-- What lies in one slot. pools lists the parts (lot, number) of each pool of nonces, and maskOf the line of each lane of the tables. -/
structure Slot where
  (lots : List Lot) (nonces : Lines) (pools : List (List (ℕ × ℕ))) (top : List Public) (rounding : Option Rounding)
  (digits : Lines) (digitTop : List Public) (masks : Lines) (maskOf : List ℕ) (high low : List Wire)
/-- The places of gates with one set of leaders. -/
structure GateRun where (senders : List ℕ) (set : U32) (bits : List (List Wire)) (mu : Wire) (sum : Place × Public) (side : Wire)
/-- All names. powers lists three vectors of powers for each slot. rounds are those after which the tops of nonces, the nonces of all
attempts, the tops of digits and the rest of these stand. -/
structure Layout where
  (profile : Profile) (order : Order) (dealing : Dealing) (slots : List (ℕ × Slot)) (powers : List (List (List Wire)))
  (gates : List GateRun) (lists : List (Picks × List ℕ)) (rounds : List ℕ)
instance : Inhabited Lot := ⟨⟨.Low, 0, 0, none, [], 0, none⟩⟩
instance : Inhabited Digits := ⟨⟨0, default, default, [], [], []⟩⟩

def Digits.of (x : layout.Digits) : Digits := ⟨x.bits.val, x.picks, x.have, x.rest.val, x.theta.val, nats x.at.val⟩
def Lot.of (x : layout.Sort) : Lot := ⟨x.kind, x.first.val, x.count.val, x.places, x.digits.val.map .of, x.from.val, x.lambda⟩
def Rounding.of (x : layout.Rounding) : Rounding :=
  ⟨.of x.lines, x.runs.val.map fun r => (r.1.val, r.2.1.val, nats r.2.2.val), x.opened.val, columnsOf x.tops.val⟩
def Slot.of (x : layout.Slot) : Slot := ⟨x.sorts.val.map .of, .of x.nonces, x.pools.val.map (pairs ·.val), x.top.val,
  x.rounding.map .of, .of x.digits, x.digit_top.val, .of x.masks, nats x.mask_of.val, x.high.val, x.low.val⟩
def GateRun.of (x : layout.GateRun) : GateRun := ⟨nats x.senders.val, x.set, columnsOf x.bits.val, x.mu, x.sum, x.side⟩
def slotsOf (l : List (Usize × layout.Slot)) : List (ℕ × Slot) := l.map fun x => (x.1.val, .of x.2)
/-- The layout of the code reads as L. -/
def IsLayout (x : layout.Layout) (L : Layout) : Prop := IsDealing x.dealing L.dealing ∧ L = ⟨.of x.profile, .of x.order, L.dealing,
  slotsOf x.slots.val, x.powers.val.map (columnsOf ·.val), x.gates.val.map .of, x.lists.val.map fun y => (y.1, nats y.2.val), nats x.rounds.val⟩

/-! ## Lanes -/
section Lanes
variable (p : Profile) (o : Order)
/-- The first and the count of the items in slot s. -/
def share (count s : ℕ) : ℕ × ℕ :=
  let each := upTo count p.slots
  (min (each * s) count, min each (count - each * s))
/-- The lane of place n of attempt a among count in the rounding. -/
def rounded (count a n : ℕ) : ℕ :=
  let x := p.top (n / upTo 1536 p.slots)
  count * x.1 + a * x.2 + n - x.1
def Lot.lanes (x : Lot) : ℕ := (shape x.kind).slots * x.count
def Lot.size (x : Lot) : ℕ := (shape x.kind).places
/-- The slot of the residues of a lane. -/
def Lot.shortSlot (x : Lot) (lane : ℕ) : ℕ := p.shortSlot (o.index x.kind (x.first + lane % x.count)) (lane / x.count)
/-- The lanes (lot, lane) whose residues lie in slot r, part by part. -/
def needs (lots : List Lot) (r : ℕ) : List (ℕ × ℕ) := lots.zipIdx.flatMap fun (x, g) =>
  let j := (shape x.kind).slots
  (((List.range (x.count * j)).map fun i => i % j * x.count + i / j).filter (x.shortSlot p o · = r)).map (g, ·)
/-- The turn of each attempt. -/
def turns (carried : List New) : List ℕ := (List.range o.attempts.length).map fun a => ((o.known o.named carried).getD [])[2 * a]!.turn
/-- The lots of slot s, and the lanes of their tables. -/
def lotsIn (s : ℕ) : List Lot × ℕ :=
  [(Kind.Kept, o.kept.length), (.Fresh, o.fresh.length), (.Low, o.attempts.length)].foldl (init := ([], 0)) fun x k =>
    let (first, count) := share p k.2 s
    if 0 < count then (x.1 ++ [⟨k.1, first, count, none, [], x.2, none⟩], x.2 + (shape k.1).slots * count) else x
/-- The places of some parts. -/
def placesOf (lots : List Lot) (parts : List (ℕ × ℕ)) : ℕ := (parts.map (lots[·.1]!.size)).sum
/-- The pools of nonces, one for each turn and slot in the order of first use, and their parts. -/
def noncePools (lots : List Lot) : List Pool × List (List (ℕ × ℕ)) :=
  let all := lots.zipIdx.flatMap fun (x, g) =>
    if x.kind = .Low then [] else (List.range x.count).map fun a => ((o.news x.kind)[x.first + a]!, g, a)
  let keys := all.foldl (fun l x => if x.1 ∈ l then l else l ++ [x.1]) []
  let parts (k : New) := (all.filter (·.1 = k)).map (·.2)
  (keys.map fun k => ⟨longLines (placesOf lots (parts k)), k.slot, if 0 < p.leaders then some k.turn else none⟩, keys.map parts)
/-- The stretches (first attempt, count) of attempts with one turn. -/
def stretches (low : Lot) (turns : List ℕ) : List (ℕ × ℕ) := (List.range' low.first low.count).foldl (init := []) fun out a =>
  if a = low.first ∨ turns[a]! ≠ turns[a - 1]! then out ++ [(a, 1)] else out.modify (out.length - 1) fun x => (x.1, x.2 + 1)
/-- The runs of lanes, slot by slot and attempt by attempt. -/
def byTop (count : ℕ) : List (ℕ × ℕ) := (List.range (p.slots * count)).map fun i => (i % count * 1536 + (p.top (i / count)).1, (p.top (i / count)).2)
/-- Line i of pool r of masks serves need i. -/
def maskOf (lots : List Lot) (size : ℕ) (masks : Lines) : List ℕ := (List.range p.slots).foldl (init := .replicate size 0) fun out r =>
  (needs p o lots r).zipIdx.foldl (init := out) fun out x => out.set (lots[x.1.1]!.start + x.1.2) (masks.lane r x.2)
/-- For each line of masks the lane that it serves. -/
def served (maskOf : List ℕ) (lines : ℕ) : List ℕ := maskOf.zipIdx.foldl (fun out x => out.set x.1 x.2) (.replicate lines noLane)
/-- The runs of lanes that cover the digits of w₁ of count attempts on n lanes. -/
def topRuns (count n : ℕ) : List (ℕ × ℕ) := (List.range p.slots).map (fun s => (count * (p.top s).1, count * (p.top s).2)) ++
  if count * 1536 < n then [(count * 1536, n - count * 1536)] else []
/-- For each lane of the sorting its lane in the rounding. -/
def sortedLanes (count : ℕ) : List ℕ := (List.range (count * 1536)).foldl (init := .replicate (count * 1536) 0) fun out i =>
  out.set ((shape .Low).lane count (i % 1536) (i / 1536)) (rounded p count (i / 1536) (i % 1536))
/-- An attempt names a new part. -/
def NamesNew : Prop := ∃ x ∈ o.named, ∃ i, x.1 = .new i
/-- The places of the lanes of all digits in their vectors of powers. counts holds the digits so far by slot and size. -/
def numbered (x : Lot) (bits : ℕ) (counts : List (List ℕ)) : List ℕ × List (List ℕ) :=
  (List.range x.lanes).foldl (init := ([], counts)) fun y lane =>
    let r := x.shortSlot p o lane
    (y.1 ++ [(y.2[r]!)[bits - 4]!], y.2.modify r (·.modify (bits - 4) (· + 1)))
def numberAll (lots : List Lot) (counts : List (List ℕ)) : List Lot × List (List ℕ) :=
  (List.range (2 * lots.length)).foldl (init := (lots, counts)) fun y i =>
    let z := numbered p o y.1[i / 2]! y.1[i / 2]!.digits[i % 2]!.bits y.2
    (y.1.modify (i / 2) fun x => { x with digits := x.digits.modify (i % 2) ({ · with place := z.1 }) }, z.2)
/-- The pools of a set of lines lie among its groups, and its lanes under the cap. -/
def Deal.Lines.Sized (l : Lines) : Prop := l.count < lanes ∧ l.groups < lanes ∧ ∀ x ∈ l.pools, x.1 + x.2 ≤ l.groups
end Lanes

/-! ## The calls -/
namespace Program
open Builder
variable [X : Engine] (p : Profile) (o : Order) (d : Dealing)
/-- A flag with its payload. -/
abbrev Flagged := Wire × List Wire
/-- The lines of the rounding for the attempts of the lot low in slot s. -/
def roundingLines (s : ℕ) (low : Lot) (turns : List ℕ) : Makes (Rounding × Dealing) :=
  if 0 < p.leaders then do
    let all := stretches low turns
    let (l, d) ← d.lines s true (all.map fun x => ⟨x.2 * 1536, 0, some turns[x.1]!⟩) .All
    need (∀ w ∈ l.words, all.length ≤ w.length ∧ w.length < lanes ∧ ∀ x ∈ w, x.2.1 < lanes ∧ x.2.2 < lanes)
    pure (⟨if 1 < p.slots then l.reorder (byTop p low.count) else l, all.zipIdx.map fun x => (x.1.1, x.1.2, l.words.map (·[x.2]!.1)),
      [], []⟩, d)
  else do
    let (l, d) ← d.lines s true [⟨low.count * 1536, s, none⟩] .First
    pure (⟨l, [], [], []⟩, d)
/-- The lots of slot s and the residues of all its lines. -/
def sources (s : ℕ) (turns : List ℕ) : Makes (Slot × Dealing) := do
  let (lots, size) := lotsIn p o s
  let (long, pools) := noncePools p o lots
  let (nonces, d) ← d.lines s true long .No
  let (rounding, d) ← if lots.getLast?.any (·.kind = .Low) then
    (fun x => (some x.1, x.2)) <$> roundingLines p d s lots[lots.length - 1]! turns else pure (none, d)
  let count (r : ℕ) := (needs p o lots r).length
  let (digits, d) ← d.lines s false ((List.range p.slots).map fun r => ⟨shortLines (2 * count r), r, none⟩) .No
  let (masks, d) ← d.lines s false ((List.range p.slots).map fun r => ⟨count r, r, none⟩) .No
  need (masks.Sized ∧ masks.pools.length = p.slots ∧ ∀ r < p.slots, count r ≤ masks.pools[r]!.2 * masks.each)
  pure (⟨lots, nonces, pools, [], rounding, digits, [], masks, maskOf p o lots size masks, [], []⟩, d)
/-- Step 1: the slots that hold a lot. -/
def allSources (turns : List ℕ) : Makes (List (ℕ × Slot) × Dealing) :=
  (List.range p.slots).foldlM (init := ([], d)) fun x s => do
    let (l, d) ← sources p o x.2 s turns
    pure (if l.lots = [] then x.1 else x.1 ++ [(s, l)], d)
/-- The places of gates on n lanes whose leaders come in turn t. -/
def gateRun (f t n : ℕ) : Makes GateRun := do
  let all := (← get).preparers
  let senders := inTurn all t (f + 1)
  let bits (family : Family) := (List.range 10).mapM fun _ => on (Build.source family .Bit n)
  let led ← (List.range f).mapM fun i => bits (.Known (word senders[i]!) (setOf (senders.take i)))
  let last ← bits (.One (setOf (senders.take f)))
  let mu ← on (Build.source .All .Residue n)
  let sum ← on (Build.sum (panel all t (f + 1)) n 1)
  let side ← on (Build.given .Residue n 1)
  let tie ← on (Build.tie side)
  (senders.zip led).forM fun x => on (Build.numbers x.1 x.2 tie)
  pure ⟨senders, setOf (senders.take f), led ++ [last], mu, sum, side⟩
/-- Step 2: the gates, with their leaders in turns. -/
def gateRuns (f count : ℕ) : Makes (List GateRun) := do
  let m := card (← get).preparers
  turnTo 0
  if count = 0 then pure [] else (List.range m).mapM fun t => gateRun f t (count * 1536 * (t + 1) / m - count * 1536 * t / m)
/-- The lanes of each vector that a list picks. -/
def pickEach (l : List Wire) (picks : Picks) : Makes (List Wire) := l.mapM fun w => on (Build.pick [w] picks)
/-- The digits with this many bits on n lanes, and these bits. The digits above them open. -/
def digitsOf (all : List Wire) (bits n ready : ℕ) : Makes (Digits × List Wire) := do
  let picks ← on (Build.picks n ready)
  let has ← on (Build.givenPublic n ready)
  let (low, rest) ← (List.range 6).foldlM (init := ([], [])) fun x i => do
    let w ← on (Build.pick [← entry all i] picks)
    if i < bits then pure (x.1 ++ [w], x.2) else pure (x.1, x.2 ++ [← «open» w ready])
  pure (⟨bits, picks, has, rest, [], []⟩, low)
def lotDigits (all : List Wire) (ready : ℕ) (x : Lot) : Makes (Lot × List Wire) := do
  let (inner, a) ← digitsOf all (shape x.kind).inner x.lanes ready
  let (outer, b) ← digitsOf all (shape x.kind).outer x.lanes ready
  pure ({ x with digits := [inner, outer] }, a ++ b)
/-- The nonces of a slot: the flags of their lots and the round of their tops. -/
def nonces (k : Code) (d : Dealing) (l : Slot) : Makes (Slot × List Flagged × ℕ) := do
  let (digits, top) ← Builder.gates.nonce k (← d.words l.nonces)
  let ready ← latest top
  let all ← l.lots.mapM fun x => if x.kind = .Low then pure (x, none) else do
    let picks ← on (Build.picks (x.count * x.size) ready)
    pure ({ x with places := some picks }, some (← Builder.gates.flag (← pickEach digits picks)))
  pure ({ l with top, lots := all.map (·.1) }, all.filterMap (·.2), ready)
/-- The digits of a slot: their bits by lot, and the round of their tops. -/
def allDigits (k : Code) (d : Dealing) (l : Slot) : Makes (Slot × List (List Wire) × ℕ) := do
  let (digits, top) ← Builder.gates.digit k (← d.words l.digits) []
  let ready ← latest top
  let all ← l.lots.mapM (lotDigits digits ready)
  pure ({ l with digitTop := top, lots := all.map (·.1) }, all.map (·.2), ready)
/-- What step 3 hands on, the rounds of the tops, and whether all slots keep them and open their last bits in the round after. -/
structure Drawn where (near : List (List Flagged)) (bits : List (List (List Wire))) (nonces digits : ℕ) (steady : Bool)
def draw (k : Code) (d : Dealing) (l : Slot) (x : Drawn) : Makes (Slot × Drawn) := do
  let (l, flags, first) ← if 0 < l.nonces.groups then nonces k d l else pure (l, [], x.nonces)
  let (l, bits, ready) ← allDigits k d l
  let last ← latest (l.lots.flatMap fun y => y.digits.flatMap (·.rest))
  pure (l, ⟨x.near ++ [flags], x.bits ++ [bits], first, ready,
    x.steady && decide ((x.nonces = 0 ∨ x.nonces = first) ∧ (x.digits = 0 ∨ x.digits = ready) ∧ last ≤ ready + 1)⟩)
/-- Step 3. -/
def allDrawn (k : Code) (d : Dealing) (all : List (ℕ × Slot)) : Makes (List (ℕ × Slot) × Drawn) :=
  all.foldlM (init := ([], ⟨[], [], 0, 0, true⟩)) fun x l => do
    turnTo l.1
    let (y, z) ← draw k d l.2 x.2
    pure (x.1 ++ [(l.1, y)], z)
/-- Step 4, up to the late entries: with a circulant code the differences open. -/
def differences (all : List (ℕ × Slot)) (ready : ℕ) : Makes (List (ℕ × Slot)) := all.mapM fun (s, l) => do
  turnTo s
  if 0 < p.leaders then pure (s, l) else do
    let r ← l.rounding.mapM fun r => do
      pure { r with opened := ← pieces (if 1 < p.slots then 1 else p.m) (← get).narrow ((share p o.attempts.length s).2 * 1536) ready }
    pure (s, { l with rounding := r })
/-- Step 5 on count attempts: the rounding, with flags and payload in the lanes of the sorting. -/
def round (count : ℕ) (r : Rounding) : Makes (Rounding × Flagged) := do
  let words ← d.words r.lines
  need (r.lines.count < lanes)
  modify ({ · with runs := topRuns p count r.lines.count })
  let (_, flag, payload) ← Builder.gates.rounding p.codeOf words
  let tops := (← get).tops
  modify ({ · with tops := [] })
  let picks ← fixed (sortedLanes p count)
  let payload ← pickEach payload picks
  pure ({ r with tops }, ← on (Build.pick [flag] picks), payload)
/-- Opens θ from the bits of places and of digits. -/
def thetas (place v : List Wire) (has : Public) : Makes (List Public) := (place.zip v).mapM fun x => do
  «open» (← on (Build.xor (← on (Build.and x.1 has)) x.2)) 0
/-- The sorting and the link to the digits. It gives the eleven bits of the payload, where a nonce has b₄ = 1, and ν'. -/
def sorted (x : Lot) (near : Flagged) (v : List Wire) : Makes (Lot × List Wire × Wire) := do
  need (near.2.length = payloadSize x.kind)
  let r ← Builder.gates.sort x.kind x.count near.1 near.2
  let (a, b) := (← entry x.digits 0, ← entry x.digits 1)
  need (a.bits ≤ r.place.length ∧ r.place.length ≤ v.length ∧ 9 ≤ r.payload.length ∧ r.payload.length ≤ 11 ∧ x.digits.length = 2)
  let θ ← thetas (r.place.take a.bits) v a.has
  let θ' ← thetas (r.place.drop a.bits) (v.drop a.bits) b.has
  let borrow ← if x.kind = .Low then pure [] else ([·]) <$> (on (Build.zeros x.lanes) >>= (on <| Build.not ·))
  on (Build.output r.lambda)
  pure ({ x with digits := [{ a with theta := θ }, { b with theta := θ' }], lambda := some r.lambda },
    r.payload.take 9 ++ borrow ++ r.payload.drop 9, r.live)
/-- The digits of n in the lanes of all lots. -/
def masked (l : Slot) (payloads : List (List Wire)) : Makes (List Wire) := do
  need (l.masks.count < lanes ∧ l.maskOf.length < lanes ∧ (∀ i ∈ l.maskOf, i < l.masks.count) ∧ ∀ x ∈ payloads, 11 ≤ x.length)
  let there ← fixed (served l.maskOf l.masks.count)
  let payload ← (List.range 11).mapM fun i => on (Build.pick (payloads.map (·[i]!)) there)
  let folded ← Builder.gates.mask p.codeOf (← d.words l.masks) payload
  pickEach folded (← fixed l.maskOf)
/-- Step 6: sorting, masks and tables. -/
def tabled (l : Slot) (near : List Flagged) (v : List (List Wire)) : Makes Slot := do
  let all ← l.lots.zipIdx.mapM fun (x, g) => do sorted x (← entry near g) (← entry v g)
  let n ← masked p d l (all.map (·.2.1))
  let live ← on (Build.concat (all.map fun y => (y.2.2, 0, y.1.lanes)))
  need (n.length = 11)
  let (high, low) ← Builder.gates.tables n live
  (high ++ low).forM fun w => on (Build.output w)
  pure { l with lots := all.map (·.1), high, low }
/-- Steps 5 and 6, with the counts of digits by slot and size. -/
def allSlots (all : List (ℕ × Slot)) (x : Drawn) : Makes (List (ℕ × Slot) × List (List ℕ)) :=
  all.zipIdx.foldlM (init := ([], .replicate p.slots [0, 0, 0])) fun y ((s, l), i) => do
    turnTo s
    let r ← l.rounding.mapM (round p d (share p o.attempts.length s).2)
    let l ← tabled p d { l with rounding := r.map (·.1) } ((← entry x.near i) ++ (r.map (·.2)).toList) (← entry x.bits i)
    let z := numberAll p o l.lots y.2
    pure (y.1 ++ [(s, { l with lots := z.1 })], z.2)
/-- The powers 1 to 2^bits - 1 of count digits, or none. Each round doubles them. -/
def powers (bits count ready : ℕ) : Makes (List Wire) :=
  if count = 0 then pure [] else do
    (List.range bits).foldlM (init := [← on (Build.given .Short count ready)]) fun out _ => do
      let more ← (out.take (2 ^ bits - 1 - out.length)).mapM fun w => do on (Build.keep [(out[out.length - 1]!, w)] none (← get).preparers)
      pure (out ++ more)
/-- Step 7. -/
def allPowers (counts : List (List ℕ)) (ready : ℕ) : Makes (List (List (List Wire))) := counts.zipIdx.mapM fun (k, r) => do
  turnTo r
  [4, 5, 6].mapM fun bits => powers bits k[bits - 4]! ready
/-- All steps, or none if the slots do not keep one time. -/
def whole (carried : List New) : Makes (Option Layout) := do
  let (all, d) ← allSources p o (.new p.codeOf (← get).preparers) (turns o carried)
  let d ← d.open false 1
  let gates ← gateRuns p.f o.gates
  let (all, x) ← allDrawn p.codeOf d all
  if x.steady then do
    let after := if NamesNew o then x.nonces else 0
    let all ← differences p o all after
    let d ← d.open true (after + 1 + if 0 < p.leaders then 0 else 1)
    let (all, counts) ← allSlots p o d all x
    let powers ← allPowers counts (x.digits + 1)
    pure (some ⟨p, o, d, all, powers, gates, (← get).lists, [x.nonces, after, x.digits, x.digits + 1]⟩)
  else pure none
end Program

/-- **Algorithm 5**: the layout and the plan of an order. -/
def Layout.new [X : Engine] (p : Profile) (t : keys.Terms) (U : U32) (o : Order) (carried : List New) :
    Option (Except Abort (Layout × X.Plan)) :=
  if p.Valid ∧ p.Fits t ∧ card U = p.m ∧ o.Fits p carried then do
    let (l, b) ← Program.whole p o carried (← Builder.begin p t U (guardsOf o.online U))
    l.elim (pure (.error .Order)) fun l => (·.map (l, ·)) <$> Build.finish b.program
  else pure (.error .Order)

/-! ## What the replies show -/
/-- The lanes of the kept lines of a pool, in order, with noLane up to count. -/
def Replies.kept (y : Replies) (l : Lines) (top : List Public) (pool count : ℕ) : Option (List ℕ) := do
  let out ← (List.range (l.pools[pool]!.2 * l.each)).foldlM (init := []) fun out i =>
    if out.length < count then (fun n => if n = 0 then out else out ++ [l.lane pool i]) <$> number y top (l.lane pool i) else pure out
  pure (out ++ .replicate (count - out.length) noLane)
/-- The lots of a slot are small, and its pools name their parts. -/
structure Slot.Formed (p : Profile) (l : Slot) : Prop where
  lots : l.lots.length ≤ 3 ∧ ∀ x ∈ l.lots, 0 < x.count ∧ x.first + x.count ≤ 64
  pools : l.nonces.Sized ∧ l.pools.length = l.nonces.pools.length ∧ ∀ k ∈ l.pools, k.length ≤ 128 ∧
    ∀ x ∈ k, x.1 < l.lots.length ∧ l.lots[x.1]!.places ≠ none ∧ x.2 < l.lots[x.1]!.count
  digits : l.digits.Sized ∧ l.digits.pools.length = p.slots
/-- For each lot of nonces the line of each place, part by part. The kept lines of a pool go to its parts in order. -/
def Slot.places (l : Slot) (y : Replies) : Option (List (List ℕ)) :=
  l.pools.zipIdx.foldlM (init := l.lots.map fun x => .replicate (if x.places = none then 0 else x.count * x.size) noLane) fun out (k, i) => do
    let list ← y.kept l.nonces l.top i (placesOf l.lots k)
    pure (k.foldl (init := (out, list)) fun z (g, a) => let n := l.lots[g]!.size
      (z.1.modify g fun row => row.take (a * n) ++ z.2.take n ++ row.drop ((a + 1) * n), z.2.drop n)).1
/-- For each lot the lines of the digits for ι and for h of each lane. The kept lines of a pool go to its needs, two to each. -/
def Slot.picked (l : Slot) (p : Profile) (o : Order) (y : Replies) : Option (List (List (List ℕ))) :=
  (List.range p.slots).foldlM (init := l.lots.map fun x => .replicate 2 (.replicate x.lanes noLane)) fun out r => do
    let list := needs p o l.lots r
    pure ((← y.kept l.digits l.digitTop r (2 * list.length)).zipIdx.foldl (init := out) fun out (line, i) =>
      out.modify list[i / 2]!.1 (·.modify (i % 2) (·.set list[i / 2]!.2 line)))
/-- The place of a kind in the order of a batch. -/
def side : Kind → ℕ | .Kept => 0 | .Fresh => 1 | .Low => 2
/-- All slots are formed, and their lots lie within the order. -/
def Layout.Formed (L : Layout) : Prop := L.profile.Valid ∧ L.order.Formed ∧ ∀ l ∈ L.slots, l.2.Formed L.profile ∧
  ∀ x ∈ l.2.lots, x.first + x.count ≤ [L.order.kept.length, L.order.fresh.length, L.order.attempts.length][side x.kind]!
/-- Which new parts K, new parts F and attempts give an output: those that lack no place and no digit. -/
def Layout.whole (L : Layout) (y : Replies) : Option (List Bool × List Bool × List Bool) := do
  let all ← L.slots.mapM fun l => do pure (l.2.lots.zip ((← l.2.places y).zip (← l.2.picked L.profile L.order y)))
  let good (k : Kind) (i : ℕ) : Bool := decide (∀ l ∈ all, ∀ x ∈ l, x.1.kind = k →
    (∀ n < x.2.1.length, x.1.first + n / x.1.size = i → x.2.1[n]! ≠ noLane) ∧
    ∀ lane < x.1.lanes, x.1.first + lane % x.1.count = i → (x.2.2[0]!)[lane]! ≠ noLane ∧ (x.2.2[1]!)[lane]! ≠ noLane)
  let stands (k : Kind) : Named → Bool | .new i => good k i | .carried _ => true
  pure ((List.range L.order.kept.length).map (good .Kept), (List.range L.order.fresh.length).map (good .Fresh),
    L.order.attempts.zipIdx.map fun (x, a) => good .Low a && stands .Kept x.1 && stands .Fresh x.2)

/-! ## The code follows -/
abbrev natLists (l : List (alloc.vec.Vec U32)) : List (List ℕ) := l.map (nats ·.val)
/-- **new follows Algorithm 5**, on formed orders. -/
def LayoutFollows : Prop := Words64 → ∀ [Engine] (p : profile.Profile) t U (o : items.Order) (carried : Slice items.New) rules,
  (Order.of o).Formed → Tells (layout.Layout.new p t U o carried rules) (Layout.new (.of p) t U (.of o) (carried.val.map .of))
    (Matches fun a b => IsLayout a.1 b.1 ∧ a.2 = b.2)
/-- **The calls on lanes and replies**, for a party and for the coordinator. -/
def RepliesFollow : Prop := Words64 →
  (∀ (p : profile.Profile) (count a n : Usize), (Profile.of p).Valid → count.val ≤ 64 → a.val < count.val → n.val < 1536 →
    layout.rounded p count a n ⦃ r => r.val = rounded (.of p) count.val a.val n.val ⦄) ∧
  (∀ a b, layout.product a b ⦃ r => r = form [(a, b)] none ⦄) ∧ (∀ k, layout.side k ⦃ r => r.val = side k ⦄) ∧
  (∀ (o : items.Order) k (i : Usize) x, ((Order.of o).news k)[i.val]? = some x → layout.new_part o k i ⦃ r => New.of r = x ⦄) ∧
  (∀ x : layout.Sort, x.count.val ≤ 64 → layout.Sort.lanes x ⦃ r => r.val = (Lot.of x).lanes ⦄ ∧
    ∀ (p : profile.Profile) (o : items.Order) (lane : Usize), (Profile.of p).Valid → (Order.of o).Small → 0 < x.count.val →
      x.first.val ≤ 64 → lane.val < lanes →
      layout.Sort.short_slot x p o lane ⦃ r => r.val = (Lot.of x).shortSlot (.of p) (.of o) lane.val ⦄) ∧
  ∀ (S : Type) (I : sign.Shown S) (s : S), let y := Replies.of (I.bits s) (I.residues s)
    (∀ (p : profile.Profile) (o : items.Order) (l : layout.Slot), (Profile.of p).Valid → (Order.of o).Small → (Slot.of l).Formed (.of p) →
      Tells (layout.Slot.places I l s) ((Slot.of l).places y) (fun a b => natLists a.val = b) ∧
      Tells (layout.Slot.picked I l p o s) ((Slot.of l).picked (.of p) (.of o) y) fun a b => a.val.map (natLists ·.val) = b) ∧
    ∀ x L, IsLayout x L → L.Formed → Tells (layout.Layout.whole I x s) (L.whole y) fun a b => columnsOf a.val = [b.1, b.2.1, b.2.2]

end Refine.Yedoma
