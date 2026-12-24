import Refine.Yedoma.Statement.Points
import Rust.YedomaEngine.Funs.Batch
/-! # A preparer and the coordinator in a batch

Section 5 of specs/yedoma.md: what a preparer reads and gives after each reply, and the items that it holds at a pass. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Terms keys.Keys name.Salt name.Request Abort)
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (Matches Words64 Valid degreeOf pointQ phi weight)
open Common (q Bytes)
open profile (Kind)
open Deal (Lines Dealing addPlane secret)
open Pieces (number opened)
open Points Play

/-- The residues of a part of a nonce. -/
structure Held where (y : List ℕ) (summands : List (List ℕ)) (own : List ℕ)
/-- The names, the own number, the new parts K, the new parts F and the carried parts, and the points of all gates. -/
structure Mind where (layout : Layout) (me : ℕ) (held : List (List Held)) (gates : List ℕ)
/-- For each named part its list (0 for K, 1 for F, 2 if carried) and its place there. -/
def Order.places (o : Order) : List (ℕ × ℕ) := (o.named.foldl (init := ([], 0)) fun x y => match y.1 with
  | .new i => (x.1 ++ [(side y.2, i)], x.2)
  | .carried _ => (x.1 ++ [(2, x.2)], x.2 + 1)).1
/-- A carried part has the form that the profile gives it. -/
def Part.Serves (x : Part) (k : Kind) (leaders : ℕ) : Prop :=
  let n := (shape k).places
  x.kind = k ∧ x.y.length = n ∧ x.summands.length = leaders ∧ (∀ l ∈ x.summands, l.length = n) ∧ x.own.length = if 0 < leaders then n else 0

namespace Mind
variable [X : Engine] (A : Matrix) (b : Mind)
/-- A step that reads the run and leaves it as it is. -/
def look {α : Type} (x : Plays α) : Plays α := fun r => (x r).map (·.1, r)
abbrev p : Profile := b.layout.profile
abbrev o : Order := b.layout.order
abbrev d : Dealing := b.layout.dealing
/-- Part K (0) or F (1) of attempt a. -/
def part (a i : ℕ) : Option Held := do
  let x ← b.o.places[2 * a + i]?
  (← b.held[x.1]?)[x.2]?

/-! ## Gates -/
/-- The numbers of leader i, or of the set, in a run of gates. -/
def gateNumbers (g : GateRun) (i : ℕ) : Plays (List ℕ) := do
  let n ← count g.mu
  (List.range 10).foldlM (init := .replicate n 0) fun out k => do
    let x ← knownBits (← entry (← entry g.bits i) k)
    need (upTo n 64 ≤ x.length)
    pure (addPlane out x (2 ^ k))
/-- Each sender of run t hands in -L μ, plus its numbers if it leads. -/
def gateTerms : Plays Unit :=
  (List.range (b.layout.gates.length * (b.p.f + 1))).forM fun i => do
    let (t, rank) := (i / (b.p.f + 1), i % (b.p.f + 1))
    let g ← entry b.layout.gates t
    if (← entry g.senders rank) = b.me then do
      let U ← preparers
      need (0 < card U)
      let own ← gateNumbers g rank
      handResidues g.sum.1 (← may (term (← residues q g.mu) (weight pointQ 0 (panel U t (b.p.f + 1)).val b.me) (decide (rank < b.p.f)) own))
/-- The sides of the ties, μ plus the reply, and the points of all gates, which add the numbers of the set. -/
def gateSides : Plays (List ℕ) := b.layout.gates.foldlM (init := []) fun all g => do
  let side ← may (plus (← residues q g.mu) 1 (← may ((← shown).residues q g.sum.2)))
  let points ← if g.set.val.testBit b.me then pure side else do
    may (plus side (phi pointQ 0 g.set.val b.me).val (← gateNumbers g b.p.f))
  giveResidues g.side side
  pure (all ++ points)

/-! ## Nonces -/
/-- The points of the sums of lines, and with leaders the points of each word and the values that the party knows. -/
def lined (L : Lines) : Plays (List ℕ × List (List ℕ) × List ℕ) := do
  let mixed ← look (b.d.mixed L)
  if b.p.leaders = 0 then pure (mixed, [], []) else do
    let x ← (List.range (b.p.leaders + 1)).foldlM (init := ([], .replicate mixed.length 0)) fun x w => do
      let own ← may (plus x.2 1 (← look (b.d.word L w true)))
      pure (x.1 ++ [← look (b.d.word L w false)], own)
    pure (mixed, x)
/-- New part a of a lot, from the lines of its places. y is the line plus its constant less 2^20 times the opened top, shifted by γ₁ - 1. -/
def newPart (l : Slot) (x : Lot) (a : ℕ) (source : List ℕ × List (List ℕ) × List ℕ) (lines : List ℕ) : Plays Held := do
  let (k, U, y) := (b.p.codeOf, ← preparers, ← shown)
  let turn := (← entry (b.o.news x.kind) (x.first + a)).turn
  need (0 < card U ∧ l.top.length ≤ 3)
  let shifts ← may (lines.mapM fun n => if n = noLane then some 0 else
    (fun h => (k.nonceConstant + q - 2 ^ 19 + 1 + q - h * 2 ^ 20) % q) <$> number y l.top n)
  let outside := if (panel U turn b.p.leaders).val.testBit b.me then 0 else 1
  may do pure ⟨← gathered source.1 lines shifts 1, ← (List.range b.p.leaders).mapM fun w => do gathered (← source.2.1[w]?) lines shifts 0,
    ← if b.p.leaders = 0 then some [] else gathered source.2.2 lines shifts outside⟩
/-- After the tops of the nonces: the residues of the new parts, and the lines that give places. -/
def nonces : Plays (List (List Held)) := b.layout.slots.foldlM (init := b.held) fun held (_, l) =>
  if l.nonces.groups = 0 then pure held else do
    let places ← may (l.places (← shown))
    let source ← b.lined l.nonces
    places.zipIdx.foldlM (init := held) fun held (lines, g) => do
      let x ← entry l.lots g
      x.places.elim (pure held) fun picks => do
        let held ← (List.range x.count).foldlM (init := held) fun held a => do
          need ((a + 1) * x.size ≤ lines.length ∧ x.first + a < held[side x.kind]!.length)
          let part ← b.newPart l x a source ((lines.drop (a * x.size)).take x.size)
          pure (held.modify (side x.kind) (·.set (x.first + a) part))
        need (lines.length ≤ x.count * x.size)
        givePicks picks (← may (spread lines fun i => (shape x.kind).lane x.count (i % x.size) (i / x.size)))
        pure held

/-! ## The rounding -/
/-- -16 A v for the vectors v that f takes from the parts of count attempts from first on. -/
def images (first count : ℕ) (f : Held → Option (List ℕ)) : Option (List ℕ) := List.flatten <$>
  (List.range' first count).mapM fun a => do times A (← f (← b.part a 0)) (← f (← b.part a 1))
/-- With a circulant code: the forms x - ξ of D'. -/
def differences : Plays Unit := b.layout.slots.forM fun (_, l) => l.rounding.forM fun r => do
  let low ← entry l.lots (l.lots.length - 1)
  let form ← (List.range low.count).foldlM (init := ← look (b.d.mixed r.lines)) fun form k =>
    may do subtract (← b.images A (low.first + k) 1 (some ·.y)) (rounded b.p low.count k) form
  Pieces.give r.opened form
/-- The side and the numbers under word w of a run of attempts with leaders. -/
def ledWord (run : ℕ × ℕ × List ℕ) (w : ℕ) : Option (List ℕ × List ℕ) := do
  let f := run.2.2.length - 1
  given (run.1 + run.2.1 ≤ 64) ()
  let points ← if w < f then b.images A run.1 run.2.1 (·.summands[w]?) else some []
  let own ← if (← b.d.entries[← run.2.2[w]?]?).Knows b.me then b.images A run.1 run.2.1 (some ·.own) else some []
  pure (points, ← if w = f then lastWords b.p.codeOf own else some own)
/-- The late numbers and the sides of their ties. -/
def late : Plays Unit := do
  let (numbers, sides) ← b.layout.slots.foldlM (init := (b.d.blank, [])) fun x (_, l) => l.rounding.elim (pure x) fun r => do
    let (numbers, sides) ← r.runs.foldlM (init := x) fun x run => run.2.2.zipIdx.foldlM (init := x) fun x (e, w) => do
      let (points, own) ← may (b.ledWord A run w)
      need (e < x.1.length ∧ x.2.length < lanes)
      pure (x.1.set e own, x.2 ++ [(e, points)])
    let shift ← may ((opened (← shown) r.opened).bind (less · b.p.codeOf.roundingConstant))
    if shift = [] then pure (numbers, sides) else do
      need (r.lines.count < lanes)
      pure (← b.d.absorb b.me r.lines (shift.take r.lines.count ++ .replicate (r.lines.count - shift.length) 0) numbers, sides)
  sides.reverse.forM fun (e, points) => do (← entry b.d.entries e).side.forM (giveResidues · points)
  b.d.enter b.me true numbers

/-! ## Digits -/
/-- After the tops of the digits: the lines that give digits, and the lanes that have one. -/
def picks : Plays Unit := b.layout.slots.forM fun (_, l) => do
  let picked ← may (l.picked b.p b.o (← shown))
  (List.range (2 * l.lots.length)).forM fun i => do
    let x ← entry (← entry l.lots (i / 2)).digits (i % 2)
    let list ← entry (← entry picked (i / 2)) (i % 2)
    givePublic x.has (having list)
    givePicks x.picks list
/-- Vector number i of powers, and its lanes. -/
def powersAt (i : ℕ) : Plays (List Wire × ℕ) := do
  let all ← entry (← entry b.layout.powers (i / 3)) (i % 3)
  pure (all, ← all.head?.elim (pure 0) count)
/-- The number of the vector of powers for a lane. -/
def vectorOf (x : Lot) (z : Digits) (lane : ℕ) : ℕ := 3 * x.shortSlot b.p b.o lane + z.bits - 4
/-- After their last bits: a digit is its line plus k_p less the opened part of the fold, modulo p. -/
def digits : Plays Unit := do
  let y ← shown
  let room ← (List.range (3 * b.p.slots)).mapM fun i => do pure (List.replicate (← b.powersAt i).2 0)
  let all ← b.layout.slots.foldlM (init := room) fun all (_, l) => do
    let picked ← may (l.picked b.p b.o y)
    let mixed ← look (b.d.mixed l.digits)
    (List.range (2 * picked.length)).foldlM (init := all) fun all i => do
      (← entry (← entry picked (i / 2)) (i % 2)).zipIdx.foldlM (init := all) fun all (line, lane) =>
        if line = noLane then pure all else may do
          let x ← l.lots[i / 2]?
          let z ← x.digits[i % 2]?
          let part := 64 * (← number y l.digitTop line) + 2 ^ z.bits * (← number y z.rest lane)
          let (k, place, v) := (b.vectorOf x z lane, ← z.place[lane]?, ← mixed[line]?)
          given (l.digitTop.length ≤ 4 ∧ 4 ≤ z.bits ∧ z.bits + z.rest.length ≤ 6 ∧ lane < lanes ∧ v < 1021 ∧ place < (← all[k]?).length)
            (all.modify k (·.set place (digitOf b.p.codeOf v part)))
  all.zipIdx.reverse.forM fun (points, i) =>
    if points = [] then pure () else do giveResidues (← entry (← entry (← entry b.layout.powers (i / 3)) (i % 3)) 0) points

/-- After Join: the fixed lists, the early numbers and the terms of gates. -/
def first : Plays Mind := do
  b.layout.lists.reverse.forM fun x => givePicks x.1 x.2
  b.d.enter b.me false []
  b.gateTerms
  pure { b with layout.lists := [] }
/-- The step x if p holds, and else the value a. -/
def onlyIf {α : Type} (p : Prop) (a : α) (x : Plays α) : Plays α := if p then x else pure a
/-- What the next round needs. -/
def work : Plays Mind := do
  let (r, opens) := (b.layout.rounds, if b.p.leaders = 0 then 1 else 0)
  need (b.layout.Formed ∧ b.me < 32 ∧ b.layout.gates.length ≤ 32 ∧ b.layout.slots.length ≤ 32 ∧ r[1]! < 2 ^ 32)
  let done ← Play.done
  let b ← onlyIf (done = 0) b b.first
  let b ← onlyIf (done = 1) b (({ b with gates := · }) <$> b.gateSides)
  let b ← onlyIf (done = r[0]! ∧ 0 < done) b (({ b with held := · }) <$> b.nonces)
  onlyIf (done = r[1]! ∧ opens = 1) () (b.differences A)
  onlyIf (done = r[1]! + opens) () (b.late A)
  onlyIf (done = r[2]!) () b.picks
  onlyIf (done = r[3]!) () b.digits
  pure b

/-! ## Outputs -/
/-- The points of [V = k] for all digits of each slot and size, at k count + lane. -/
def hot : Plays (List (List ℕ)) := (List.range (3 * b.p.slots)).mapM fun i => do
  let (powers, n) ← b.powersAt i
  let points ← powers.mapM (residues 1021)
  may (List.flatten <$> (lagrange (16 * 2 ^ (i % 3))).mapM (evaluate points · n))
/-- The vectors b (0) or a (1) of part a of a lot: the one-hot vector of the digit, read at k xor θ. -/
def vectors (y : Replies) (x : Lot) (a i size : ℕ) (hot : List (List ℕ)) : Option (List ℕ) := do
  let z ← x.digits[i]?
  given (4 ≤ z.bits ∧ z.bits ≤ 6) ()
  List.flatten <$> (List.range (shape x.kind).slots).mapM fun j => do
    let lane := j * x.count + a
    let table ← hot[b.vectorOf x z lane]?
    entries table (← number y z.theta lane) (← z.place[lane]?) (table.length / 2 ^ z.bits) size
/-- The slots of part a of a lot in slot s, where zeta holds the sums of the lines of masks. -/
def near (s : ℕ) (l : Slot) (x : Lot) (a : ℕ) (hot : List (List ℕ)) (zeta : List ℕ) : Plays Near := do
  let (t, y, k) := (← terms, ← shown, shape x.kind)
  need (Valid t ∧ Under 1021 zeta ∧ x.start < lanes)
  let m := degreeOf t
  let lambda ← x.lambda.elim (pure (planar m k.slots fun _ _ => false)) fun w => do may (strided m [← bits w] a x.count k.slots)
  let (high, low) := (← l.high.mapM bits, ← l.low.mapM bits)
  let c := (b.p.codeOf.shortConstant + maskConstant x.kind) % 1021
  may do pure ⟨s, ← b.vectors y x a 1 (k.places / 2 ^ k.inner) hot, ← b.vectors y x a 0 (2 ^ k.inner) hot,
    ← (List.range k.slots).mapM fun j => do pure ((1021 - ((← zeta[← l.maskOf[x.start + j * x.count + a]?]?) + c) % 1021) % 1021),
    lambda, ← strided m high (x.start + a) x.count k.slots, ← strided m low (x.start + a) x.count k.slots⟩
/-- The points of w₁ of attempt a, slot by slot. -/
def top (r : Rounding) (a : ℕ) : Plays (List (List U64)) := do
  let t ← terms
  need (Valid t)
  (List.range b.p.slots).mapM fun s => do
    let all ← (List.range 4).mapM fun i => do bits (← entry (← entry r.tops i) s)
    may (strided (degreeOf t) all (a * (b.p.top s).2) 1 (b.p.top s).2)
def origin (index : ℕ) : Plays Origin := do pure ⟨← rid, index, ← preparers, b.o.online⟩
/-- The parts of a lot of nonces, and the low parts of attempts. good marks those that give an output. -/
def parts (s : ℕ) (l : Slot) (x : Lot) (good : List Bool) (hot : List (List ℕ)) (zeta : List ℕ) : Plays (List (Option Part)) :=
  (List.range x.count).mapM fun a => do
    let i := x.first + a
    if ← entry good i then do
      let near ← b.near s l x a hot zeta
      let h ← entry (← entry b.held (side x.kind)) i
      pure (some ⟨← b.origin (b.o.index x.kind i), x.kind, ← entry (b.o.news x.kind) i, h.y, h.summands, h.own, near⟩)
    else pure none
def lows (s : ℕ) (l : Slot) (x : Lot) (good : List Bool) (hot : List (List ℕ)) (zeta : List ℕ) : Plays (List (Option Low)) :=
  (List.range x.count).mapM fun a => do
    if ← entry good (x.first + a) then do
      let origin ← b.origin (b.o.index .Low (x.first + a))
      l.rounding.mapM fun r => do
        let near ← b.near s l x a hot zeta
        pure ⟨origin, ← b.top r a, near⟩
    else pure none
/-- All that a pass with the last digest g gives. -/
def made (g : Tag) : Plays Outputs := do
  need (b.layout.Formed ∧ b.layout.slots.length ≤ 32)
  let good ← may (b.layout.whole (← shown))
  let gates ← (List.range b.o.gates).mapM fun i => do
    need ((i + 1) * 1536 ≤ b.gates.length)
    pure (⟨← b.origin (b.o.gate i), (b.gates.drop (i * 1536)).take 1536⟩ : Gate)
  let hot ← b.hot
  b.layout.slots.foldlM (init := ⟨g, [], [], [], gates⟩) fun out (s, l) => do
    let zeta ← look (b.d.mixed l.masks)
    l.lots.foldlM (init := out) fun out x => match x.kind with
      | .Kept => do pure { out with kept := out.kept ++ (← b.parts s l x good.1 hot zeta) }
      | .Fresh => do pure { out with fresh := out.fresh ++ (← b.parts s l x good.2.1 hot zeta) }
      | .Low => do pure { out with attempts := out.attempts ++ (← b.lows s l x good.2.2 hot zeta) }
end Mind

/-! ## The calls -/
variable [X : Engine]
structure Batch where (run : X.Run) (mind : Mind)
namespace Batch
/-- Builds the program, names the batch and gives the message of Join. -/
def start (G : Group) (k : keys.Keys) (salt : name.Salt) (r : name.Request) (o : Order) (carried : List Part) :
    Option (Except Abort (Batch × Bytes)) :=
  if ¬ G.profile.Valid ∨ r.kid ≠ G.kid ∨ r.outsiders ≠ 0#u32 then pure (.error .Order)
  else if ¬ (o.carried.length ≤ carried.length ∧ ∀ x ∈ carried.zip o.carried, x.1.Serves x.2.2 G.profile.leaders) then pure (.error .Used)
  else if o.carried.length ≠ carried.length then pure (.error .Order) else do
    match ← Layout.new G.profile k.terms r.preparers o (carried.map (·.new)) with
    | .error e => pure (.error e)
    | .ok (L, P) => do
      let empty (n : ℕ) : List Held := .replicate n ⟨[], [], []⟩
      (·.map fun x => (⟨x.1, L, k.me.val, [empty o.kept.length, empty o.fresh.length, carried.map fun c => ⟨c.y, c.summands, c.own⟩], []⟩, x.2)) <$>
        Play.start k salt r (Order.held (carried.map fun c => (c.origin, c.new))) P
/-- Takes a reply, and gives the next message. -/
def step (G : Group) (k : keys.Keys) (reply : Slice U8) : Does Batch (Except Abort Bytes) := fun b => do
  match ← take k reply b.run with
  | (.error e, r) => pure (.error e, { b with run := r })
  | (.ok _, r) => do
    let (m, r) ← b.mind.work G.A r
    let (out, r) ← send k r
    pure (out, ⟨r, m⟩)
def waits (b : Batch) : Option Bool := (Play.waits b.run).map (·.1)
/-- Takes the reply to Verdict. -/
def finish (b : Batch) (reply : Slice U8) : Option (Except Abort Outputs) := do
  match ← Play.finish reply b.run with
  | (.error e, _) => pure (.error e)
  | (.ok g, r) => (.ok ·.1) <$> b.mind.made g r
end Batch

/-- The coordinator's state in a batch. -/
structure Watch where (relay : X.Relay) (layout : Layout) (rid : Tag)
namespace Watch
def new (G : Group) (t : keys.Terms) (r : name.Request) (o : Order) (carried : List (Origin × New)) : Option (Except Abort Watch) := do
  match ← Layout.new G.profile t r.preparers o (carried.map (·.2)) with
  | .error e => pure (.error e)
  | .ok (L, P) =>
    let rid := tagOf (SeedEngine.rid r (Order.held carried))
    (fun c => .ok ⟨c, { L with lists := [] }, rid⟩) <$> Pass.new P rid
def round (m : Slice (alloc.vec.Vec U8)) : Does Watch (Except Abort (List Bytes)) := fun w =>
  (Pass.round m w.relay).map fun x => (x.1, { w with relay := x.2 })
/-- After the replies to Verdict, what the batch has shown. -/
def seen (w : Watch) : Option (Option Outcomes) := do
  if (← Pass.ended w.relay).1 then do
    given w.layout.Formed ()
    let good ← w.layout.whole (relayed w.relay)
    pure (some ⟨w.rid, (← Pass.digest w.relay).1, good.1, good.2.1, good.2.2⟩)
  else pure none
end Watch

/-! ## The code follows -/
def Held.of (h : batch.Held) : Held := ⟨secret h.y, natLists h.summands.val.val, secret h.own⟩
def IsBatch (c : batch.Batch) (b : Batch) : Prop := c.run = b.run ∧ IsLayout c.layout b.mind.layout ∧ c.me.val = b.mind.me ∧
  c.held.val.map (·.val.map Held.of) = b.mind.held ∧ c.named.val.flatMap (Deal.pairs ·.val) = b.mind.o.places ∧ secret c.gates = b.mind.gates
def IsWatch (c : batch.Watch) (w : Watch) : Prop := c.relay = w.relay ∧ IsLayout c.layout w.layout ∧ c.rid = w.rid

/-- **A preparer's calls follow these steps**, on a formed order and the parts at the listed places. -/
def BatchFollows : Prop := Words64 → ∀ [Engine] g G, IsGroup g G → ∀ k,
  (∀ salt r (o : items.Order) (parts : Slice (pool.Held items.Part)) (places : Slice Usize) carried, (Order.of o).Formed →
    places.val.length < 2 ^ 16 → places.val.mapM (fun i => parts.val[i.val]?.map (Part.of ·.item)) = some carried →
    Tells (batch.Batch.start g k salt r o parts places) (Batch.start G k salt r (.of o) carried)
      (Matches fun a b => IsBatch a.1 b.1 ∧ bytes a.2.val = b.2)) ∧
  ∀ c b, IsBatch c b → Tells (batch.Batch.waits_for_verdict c) b.waits Eq ∧ ∀ reply,
    Follows (batch.Batch.step c g k reply) (Batch.step G k reply b) (Matches (bytes ·.val = ·)) IsBatch ∧
    Tells (batch.Batch.finish c reply) (b.finish reply) (Matches (Outputs.of · = ·))

/-- **The coordinator's calls follow these steps.** -/
def WatchFollows : Prop := Words64 → ∀ [Engine],
  (∀ g t (r : name.Request) (o : items.Order) (carried : Slice (items.Origin × items.New)), (Order.of o).Formed →
    carried.val.length < lanes → r.body.val.length < 2 ^ 32 → r.salts.val.length < 2 ^ 32 →
    Tells (batch.Watch.new g t r o carried) (Watch.new (.of g) t r (.of o) (carried.val.map fun a => (.of a.1, .of a.2))) (Matches IsWatch)) ∧
  ∀ c w, IsWatch c w → Tells (batch.Watch.seen c) w.seen (·.map Outcomes.of = ·) ∧
    ∀ m, Follows (batch.Watch.round c m) (Watch.round m w) (Matches (owned ·.val = ·)) IsWatch

end Refine.Yedoma
