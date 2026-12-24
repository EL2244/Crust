import Refine.LargeEngine.Statement.Frames
/-! # Pools, streams, lists and slices

Section 2 of specs/large-engine.md on pair keys: what a dealer draws and lists, and what the coordinator hands to each holder. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Common (Bytes)

/-! ## Pools -/
/-- The parts of the words of a code. The cover of a gate has no frame. -/
def partsOf : Code → List (Ring × Option Kind)
  | .Source ρ s => [(ρ, some (.Wire s))]
  | .Gate ρ => [(ρ, some .Gate), (ρ, none)]
  | .Zero ρ whole => [(ρ, some (.Zero whole))]
  | .Lift ρ => [(ρ, some (.Wire .Lanes)), (.Bit, some (.Zero false))]
def ringOf : Code → Ring | .Source ρ _ | .Gate ρ | .Zero ρ _ | .Lift ρ => ρ
def kindOf : Code → Kind | .Source _ s => .Wire s | .Gate _ => .Gate | .Zero _ whole => .Zero whole | .Lift _ => .Wire .Lanes
/-- The groups G of a pool, and its dealers. -/
def groupCount (t : Terms) (ρ : Ring) (count : ℕ) : ℕ := upTo count ((t.n.val - t.f.val) * coords ρ)
def dealersOf (t : Terms) (ρ : Ring) (count : ℕ) : ℕ := upTo count (groupCount t ρ count * coords ρ) + t.f.val
/-- The first dealer of pool k. -/
def firstOf (t : Terms) (rid : Bytes) (pools : List (Code × Usize)) (k : ℕ) : ℕ :=
  ((rid.getD 0 0).val + ((pools.take k).map fun x =>
    if ringOf x.1 = ringOf (pools.getD k (.Gate .Bit, 0#usize)).1 then dealersOf t (ringOf x.1) x.2.val else 0).sum) % t.n.val
/-- The element with the number a. -/
def label (ρ : Ring) (a : ℕ) : Pt ρ := match ρ with | .Q => (a : Pt .Q) | ρ => digits (zed ρ) a
/-- The values modulo 2. -/
def parity (ρ : Ring) (x : Grid) : Grid := { x with val := fun c i => low ρ 1 (x.val c i) }
/-- Plane k of x is added to plane number k of cols. -/
def scatter (planes : ℕ) (cols : List ℕ) (x : Grid) : Grid :=
  ⟨planes, x.count, fun a i => ∑ k ∈ range cols.length, if cols.getD k 0 = a then x.val k i else 0⟩

/-- One part of a pool. A pile holds the words of its dealers: plane w r + t is word t of the dealer with rank r, and lane c G + g its
column c in group g. -/
structure Pool where
  t : Terms
  ρ : Ring
  count : ℕ
  first : ℕ

namespace Pool
variable (p : Pool)
def Ok : Prop := Valid p.t ∧ 1 ≤ p.count ∧ p.count < 2 ^ 37 ∧ p.first < p.t.n.val
def groups : ℕ := groupCount p.t p.ρ p.count
def dealers : ℕ := dealersOf p.t p.ρ p.count
/-- The dealers but the last f, and the words of a dealer. -/
def rows : ℕ := p.dealers - p.t.f.val
def words : ℕ := coords p.ρ * p.groups
def rank (j : ℕ) : ℕ := (j + p.t.n.val - p.first) % p.t.n.val
def Deals (j : ℕ) : Prop := p.rank j < p.dealers
def empty (columns : ℕ) : Grid := .zero (coords p.ρ * p.dealers) (columns * p.groups)
/-- Adds the words of dealer j, where plane c of x holds column c of all of them. -/
def add (g : Grid) (j : ℕ) (x : Grid) : Grid := ⟨g.planes, g.count, fun a l => g.val a l +
  if a / coords p.ρ = p.rank j ∧ l / p.groups < x.planes then x.val (l / p.groups) (a % coords p.ρ * p.groups + l % p.groups) else 0⟩
/-- The Cauchy matrix V, over the field modulo 2 or q. -/
def cauchy : Mat := let (ρ, f) := (primeOf p.ρ, p.t.f.val)
  expand ρ ((List.range (p.rows * f)).map fun i => Ring.inverse (label ρ (i / f) - label ρ (p.t.n.val - f + i % f))) f
/-- **The mix.** Word r G + g of the pool is that of row r, plus V times those of the last f dealers. -/
def mix (g : Grid) : Grid := ⟨g.count / p.groups, p.count, fun c i => let (r, l) := (i / p.groups, c * p.groups + i % p.groups)
  g.val r l + ∑ k ∈ range (p.t.f.val * coords p.ρ), p.cauchy.val r k * g.val (coords p.ρ * p.rows + k) l⟩
end Pool

/-! ## Streams -/
/-- The streams of a party: toward each holder, from each holder, and those of its keys of three. -/
structure Taps where
  out : List Source
  inn : List Source
  trio : List Source
def tapsOf (t : Terms) (me : ℕ) (pairs : List Bytes) (own rid : Bytes) : Taps :=
  let each (names : ℕ → Bytes) : List Source :=
    pairs.zipIdx.map fun x => (prf (if x.2 = me then own else x.1) "large-engine/deal" (rid ++ names x.2), 0)
  ⟨each (ends t me), each (ends t · me), []⟩
/-- Planes in turn from one stream, and from each stream of a list. -/
def drawGrid (ρ : Ring) (planes count : ℕ) (s : Source) : Option (Grid × Source) :=
  (fun (x : List (List ℕ) × Source) => (Grid.ofLists count x.1, x.2)) <$>
    (List.range planes).foldlM (init := ([], s)) fun x _ => (fun y => (x.1 ++ [y.1], y.2)) <$> drawPlane ρ (bitsOf ρ) count x.2
def drawEach (ρ : Ring) (planes count : ℕ → ℕ) (l : List Source) : Option (List (Grid × Source)) :=
  l.zipIdx.mapM fun x => drawGrid ρ (planes x.2) (count x.2) x.1
def drawnAt (l : List (Grid × Source)) (j : ℕ) : Grid := (l.map (·.1)).getD j (.zero 0 0)

namespace Pool
variable (p : Pool) (me : ℕ)
/-- The values toward all holders, by columns, and the pile of those from all other dealers. -/
def read (s : Taps) : Option (Grid × Grid × Taps) := do
  let (w, G) := (coords p.ρ, p.groups)
  let out ← drawEach p.ρ (fun _ => if p.Deals me then w else 0) (fun _ => p.words) s.out
  let inn ← drawEach p.ρ (fun l => if l ≠ me ∧ p.Deals l then w else 0) (fun _ => p.words) s.inn
  pure (⟨p.t.n.val * w, p.words, fun k i => (drawnAt out (k / w)).val (i / G) (k % w * G + i % G)⟩,
    ⟨w * p.dealers, w * G, fun a => (drawnAt inn ((p.first + a / w) % p.t.n.val)).val (a % w)⟩,
    { s with out := out.map (·.2), inn := inn.map (·.2) })
/-- **A dealer lists stream less word** on its left columns, and takes its own point from the word. It gives the drafts, the unknowns and
the list. -/
def list (sent pile : Grid) (κ : Kind) (values : Option Grid) : Grid × Grid × Bits :=
  if p.Deals me then
    let F : Frame := ⟨p.t, κ, (me + 1) % p.t.n.val⟩
    let x := F.complete p.ρ (some sent) values p.words
    (p.mix (p.add pile me (x.1.rows ((F.others - 1) * coords p.ρ) (coords p.ρ))), x.2,
      (F.listed p.ρ).flatMap fun k => planeText p.ρ p.words fun i => sent.val (F.plane p.ρ k) i - x.1.val k i)
  else (p.mix pile, .zero (p.t.slots.val * lanes p.ρ) p.words, [])
end Pool

/-! ## Chosen wires -/
/-- Runs of lanes, each with its first lane and length, and their sum. -/
abbrev Runs := List (ℕ × ℕ) × ℕ
def RunsOk (count : ℕ) (x : Runs) : Prop := (∀ y ∈ x.1, y.1 + y.2 ≤ count) ∧ (x.1.map (·.2)).sum = x.2 ∧ x.2 ≤ count
/-- Adds the lanes of x from a on, one run after another, at the places of the runs, and the reverse. -/
def spread (x : Grid) : List (ℕ × ℕ) → ℕ → Grid → Grid
  | [], _, g => g
  | y :: l, a, g => spread x l (a + y.2) (g.addAt y.1 (x.part a y.2))
def collect (x : Grid) : List (ℕ × ℕ) → ℕ → Grid → Grid
  | [], _, g => g
  | y :: l, a, g => collect x l (a + y.2) (g.addAt a (x.part y.1 y.2))
/-- **A holder deals its runs** with these values. It gives the drafts and the list. -/
def choose (t : Terms) (ρ : Ring) (me : ℕ) (shape : Shape) (runs : List Runs) (values : Grid) (s : Taps) : Option (Grid × Bits × Taps) := do
  let (w, mine) := (coords ρ, runs.getD me ([], 0))
  let out ← drawEach ρ (fun l => if l = me then 0 else w) (fun _ => mine.2) s.out
  let inn ← drawEach ρ (fun l => if l = me then 0 else w) (fun l => (runs.getD l ([], 0)).2) s.inn
  let s := { s with out := out.map (·.2), inn := inn.map (·.2) }
  let sent : Grid := ⟨t.n.val * w, mine.2, fun k => (drawnAt out (k / w)).val (k % w)⟩
  let drafts := (List.range t.n.val).foldl (init := Grid.zero w values.count) fun g l => spread (drawnAt inn l) (runs.getD l ([], 0)).1 0 g
  let F : Frame := ⟨t, .Aimed shape, (me + 1) % t.n.val⟩
  let word := (F.complete ρ (some sent) (some (collect values mine.1 0 (.zero values.planes mine.2))) mine.2).1
  pure <| if mine.2 = 0 then (drafts, [], s) else (spread (word.rows ((F.others - 1) * w) w) mine.1 0 drafts,
    (List.range ((F.others - 1) * w)).flatMap fun k => planeText ρ mine.2 fun i => sent.val (F.plane ρ k) i - word.val k i, s)
/-- **The coordinator adds the list of dealer j** to the corrections x at all holders. -/
def chosen (t : Terms) (ρ : Ring) (j : ℕ) (runs : Runs) (x : Grid) (l : Bits) : Except Abort (Grid × Bits) :=
  let cols := (List.range ((t.n.val - t.f.val - 1) * coords ρ)).map (Frame.plane ⟨t, .Aimed .Lanes, (j + 1) % t.n.val⟩ ρ)
  (fun y => (spread (scatter x.planes cols y.1) runs.1 0 x, y.2)) <$> takeGrid ρ (bitsOf ρ) cols.length runs.2 l

/-! ## Slices -/
/-- The least τ up to 16 and n with the greatest ⌊idle τ / n⌋ / τ. -/
def turnsOf (n idle : ℕ) : ℕ := ((List.range (min n 16 + 1)).drop 2).foldl (init := 1) fun turns k =>
  if idle * turns / n * k < idle * k / n * turns then k else turns
/-- The pieces of a vector: first lane, lanes and start. -/
def pieces (t : Terms) (ρ : Ring) (κ : Kind) (count shift : ℕ) : List (ℕ × ℕ × ℕ) :=
  let turns := turnsOf t.n.val (t.f.val + (unknowns t ρ κ []).length / coords ρ)
  let parts := min (max (count / 32) 1) turns
  (List.range parts).map fun k =>
    (count * k / parts, count * (k + 1) / parts - count * k / parts, t.n.val * ((k * turns / parts + shift) % turns) / turns)
/-- Word less correction on the left columns of holder j, and the unknowns. -/
def Frame.slices (F : Frame) (ρ : Ring) (x values : Option Grid) (count : ℕ) : (ℕ → Bits) × Grid :=
  let y := F.complete ρ x values count
  (fun j => ((List.range (F.others * coords ρ)).filter fun k => F.Left ρ k ∧ F.holder (F.free + k / coords ρ) = j).flatMap fun k =>
    planeText ρ count fun i => y.1.val k i - (x.map fun x => x.val (F.plane ρ k) i).getD 0, y.2)
/-- **The coordinator hands out slices** from the corrections x and the values, piece by piece, and keeps the shifts. -/
def hand (t : Terms) (ρ : Ring) (κ : Kind) (count shift : ℕ) (x values : Option Grid) : (ℕ → Bits) × Grid :=
  let all := (pieces t ρ κ count shift).map fun y =>
    (y.1, Frame.slices ⟨t, κ, y.2.2⟩ ρ (x.map (·.part y.1 y.2.1)) (values.map (·.part y.1 y.2.1)) y.2.1)
  (fun j => all.flatMap (·.2.1 j), all.foldl (init := .zero (unknowns t ρ κ []).length count) fun g y => g.addAt y.1 y.2.2)
/-- **A holder adds its slices** to its drafts x. -/
def takeSlices (t : Terms) (ρ : Ring) (me : ℕ) (κ : Kind) (shift : ℕ) (x : Grid) (l : Bits) : Except Abort (Grid × Bits) :=
  (pieces t ρ κ x.count shift).foldlM (init := (x, l)) fun z y =>
    let (F, place) : Frame × ℕ := (⟨t, κ, y.2.2⟩, (me + t.n.val - y.2.2) % t.n.val)
    let cols := (List.range (coords ρ)).filter fun c => F.free ≤ place ∧ F.Left ρ ((place - F.free) * coords ρ + c)
    (fun v => (z.1.addAt y.1 (scatter (coords ρ) cols v.1), v.2)) <$> takeGrid ρ (bitsOf ρ) cols.length y.2.1 z.2
/-- The lanes a to a + count of part, added at lane b. -/
def gather (x : Grid) (b : ℕ) (part : Grid) (a count : ℕ) : Grid := x.addAt b (part.part a count)

/-! ## Readings -/
structure IsDealt {Self : Type} {ty : UScalarTy} (d : supply.Dealt Self (UScalar ty)) (p : Pool) (columns : ℕ) (g : Grid) : Prop where
  sizes : d.groups.val = p.groups ∧ d.count.val = p.count ∧ d.first.val = p.first
  shape : g.planes = coords p.ρ * p.dealers ∧ g.count = columns * p.groups ∧ columns < 2 ^ 16
  head : Holds p.ρ d.head (g.rows 0 (upTo p.count p.groups))
  tail : Holds p.ρ d.tail (g.rows (coords p.ρ * p.rows) (p.t.f.val * coords p.ρ))
def IsStreams (s : supply.Streams) (x : Taps) : Prop :=
  List.Forall₂ From s.to.val x.out ∧ List.Forall₂ From s.from.val x.inn ∧ List.Forall₂ From s.groups.val x.trio
/-- One stream toward and one from each holder. -/
def Taps.Fit (x : Taps) (t : Terms) : Prop := x.out.length = t.n.val ∧ x.inn.length = t.n.val
def runsOf (x : alloc.vec.Vec (Usize × Usize) × Usize) : Runs := (x.1.val.map pairOf, x.2.val)
def AreWritten (l : List text.Text) (b : List Bits) : Prop := List.Forall₂ Wrote l b
/-- The fits and frames that were built for these terms. -/
def FitsOk (t : Terms) (x : supply.Fits) : Prop := ∀ y ∈ x.val, IsFit y.1 y.2 ⟨t, y.2.frame.kind, y.2.frame.start.val⟩
def TurnsOk (t : Terms) (x : supply.Turns) : Prop := ∀ y ∈ x.val, IsFrame (if y.1 then .Q else .Bit) y.2 ⟨t, y.2.kind, y.2.start.val⟩
/-- All frames in use have an information set. -/
def Framing (t : Terms) : Prop := ∀ ρ κ start, Frame.Ok ⟨t, κ, start⟩ ρ → Frame.Informed ⟨t, κ, start⟩ ρ
/-- A refusal, or a result with the rest of the text. -/
def Took {α : Type} (r : core.result.Result Unit Abort) (x : text.Text) (y : Except Abort (α × Bits)) (P : α → Prop) : Prop :=
  match y with
  | .ok y => r = .Ok () ∧ Reads x y.2 ∧ P y.1
  | .error e => r = .Err e

/-! ## Claims -/
/-- **Parts, first dealers and streams.** -/
def Pooled : Prop := Words64 → (∀ code, supply.parts code ⦃ r => r.val = partsOf code ⦄ ∧ supply.ring code = .ok (ringOf code)) ∧ ∀ t, Valid t →
  (∀ ρ (count : Usize), supply.groups t ρ count ⦃ r => r.val = groupCount t ρ count.val ⦄) ∧
  (∀ rid (pools : Slice (Code × Usize)) (k : Usize), k.val < pools.val.length → pools.val.length < 2 ^ 40 →
    (∀ x ∈ pools.val, 1 ≤ x.2.val ∧ x.2.val < 2 ^ 37) → supply.first t rid pools k ⦃ r => r.val = firstOf t (bytes rid.val) pools.val k.val ⦄) ∧
  ∀ (me : Usize) (pairs : Slice (Array U8 32#usize)) own rid, supply.Streams.new (t, me) pairs own rid ⦃ r =>
    IsStreams r (tapsOf t me.val (pairs.val.map fun k => bytes k.val) (bytes own.val) (bytes rid.val)) ⦄
/-- **Piles.** -/
def Piled : Prop := Each fun B ρ => ∀ t (count first : Usize), let p : Pool := ⟨t, ρ, count.val, first.val⟩; p.Ok →
  (∀ columns : Usize, columns.val ≤ 2 * t.n.val * coords ρ →
    supply.Dealt.new B t columns (count, first) ⦃ r => IsDealt r p columns.val (p.empty columns.val) ⦄) ∧
  ∀ d columns g, IsDealt d p columns g → supply.Dealt.words B d ⦃ r => r.val = p.words ⦄ ∧
    (∀ a, supply.Dealt.mix B d t a ⦃ r => Holds ρ r (p.mix g) ⦄) ∧ ∀ j : Usize, j.val < t.n.val →
      supply.Dealt.deals B d t j ⦃ r => (r = true ↔ p.Deals j.val) ⦄ ∧ (p.Deals j.val →
      (∀ (c : Usize) (x : Slice _) f, c.val < columns → Plane ρ p.words x.val f → supply.Dealt.add B d t j c x ⦃ r =>
        IsDealt r p columns (p.add g j.val (scatter (c.val + 1) [c.val] ⟨1, p.words, fun _ => f⟩)) ⦄) ∧
      ∀ x h, Holds ρ x h → h.planes ≤ columns → h.count = p.words →
        supply.Dealt.add_all B d t j x ⦃ r => IsDealt r p columns (p.add g j.val h) ⦄)
/-- **Draws and lists of a dealer.** -/
def Listed : Prop := Each fun B ρ => ∀ t (count first me : Usize), let p : Pool := ⟨t, ρ, count.val, first.val⟩; p.Ok → me.val < t.n.val →
  (∀ st s y, IsStreams st s → s.Fit t → p.read me.val s = some y → supply.Streams.read B st t me (count, first) ⦃ (a, d) st' =>
    Holds ρ a y.1 ∧ IsDealt d p (coords ρ) y.2.1 ∧ IsStreams st' y.2.2 ⦄) ∧
  ∀ a sent d pile κ v values out l without, Framing t → InUse t ρ κ → Holds ρ a sent → IsDealt d p (coords ρ) pile → MayHold ρ v values →
    sent.count = p.words → (p.Deals me.val → Frame.Feeds ⟨t, κ, (me.val + 1) % t.n.val⟩ ρ (some sent) values p.words) →
    Wrote out l → l.length < 2 ^ 59 + 2 ^ 58 → supply.list B t me (a, d) (κ, v) out without ⦃ (x, u) out' =>
      let y := p.list me.val sent pile κ values; Holds ρ x y.1 ∧ Holds ρ u y.2.1 ∧ Wrote out' (l ++ y.2.2) ⦄
/-- **Chosen wires,** at a holder and at the coordinator, which returns on all texts. -/
def Chose : Prop := Each fun B ρ => ρ ≠ .Huge → ∀ t (j : Usize), Valid t → j.val < t.n.val →
  (∀ st s shape (runs : Slice _) v values out l y, Laned' shape → IsStreams st s → s.Fit t → runs.val.length = t.n.val → Holds ρ v values →
    values.planes = (unknowns t ρ (.Wire shape) []).length → values.count < 2 ^ 37 → (∀ x ∈ runs.val, RunsOk values.count (runsOf x)) →
    Wrote out l → l.length < 2 ^ 59 → choose t ρ j.val shape (runs.val.map runsOf) values s = some y →
    supply.choose B (t, j) st (shape, runs) v out ⦃ x st' out' => Holds ρ x y.1 ∧ Wrote out' (l ++ y.2.1) ∧ IsStreams st' y.2.2 ⦄) ∧
  ∀ runs src l x g, Reads src l → Holds ρ x g → g.planes = t.n.val * coords ρ → RunsOk g.count (runsOf runs) →
    supply.chosen B t (j, runs) src x ⦃ r src' x' => Took r src' (chosen t ρ j.val (runsOf runs) g l) (Holds ρ x') ⦄
/-- **Slices,** at the coordinator and at a holder, which returns on all texts. -/
def Handed : Prop := (∀ t, supply.Fits.Insts.CoreDefaultDefault.default ⦃ r => r.val = [] ∧ FitsOk t r ⦄ ∧
    supply.Turns.Insts.CoreDefaultDefault.default ⦃ r => r.val = [] ∧ TurnsOk t r ⦄) ∧
  Each fun B ρ => ∀ t κ (shift : Usize), Valid t → Framing t → InUse t ρ κ → κ ≠ .Gate → shift.val < 2 ^ 62 →
    (∀ fits (count : Usize) x v g h (out : Slice _) b, FitsOk t fits → fits.val.length < 2 ^ 62 → MayHold ρ x g → MayHold ρ v h →
      Frame.Feeds ⟨t, κ, 0⟩ ρ g h count.val → AreWritten out.val b → b.length = t.n.val → (∀ l ∈ b, l.length < 2 ^ 59) →
      supply.hand B t fits (κ, count, shift) (x, v) out ⦃ r fits' out' => let y := hand t ρ κ count.val shift.val g h
        Holds ρ r y.2 ∧ AreWritten out'.val (b.zipIdx.map fun z => z.1 ++ y.1 z.2) ∧ FitsOk t fits' ∧
        fits'.val.length ≤ fits.val.length + 17 ⦄) ∧
    ∀ turns (me : Usize) src l x g, TurnsOk t turns → turns.val.length < 2 ^ 62 → me.val < t.n.val → Reads src l → Holds ρ x g →
      g.planes = coords ρ → supply.Turns.take B turns (t, me) (κ, shift) src x ⦃ r turns' src' x' =>
        Took r src' (takeSlices t ρ me.val κ shift.val g l) (Holds ρ x') ∧ TurnsOk t turns' ∧ turns'.val.length ≤ turns.val.length + 16 ⦄
/-- A claim for each ring and each instance of Held that meets its laws. -/
def EachHeld (P : {Self : Type} → {ty : UScalarTy} → base.Held Self (UScalar ty) → Ring → Prop) : Prop :=
  ∀ {Self : Type} {ty : UScalarTy} (H : base.Held Self (UScalar ty)) (ρ : Ring) [HeldLaws H ρ], P H ρ
/-- **Parities, and words of a part.** -/
def Gathered : Prop := (Each fun B ρ => ∀ x g, Holds ρ x g → supply.parity B x ⦃ r => Holds .Bit r (parity ρ g) ⦄) ∧
  EachHeld fun H ρ => ∀ x g d h (a b count : Usize), Holds ρ x g → IsData d (some (ρ, h)) → g.planes ≤ h.planes → a.val + count.val ≤ h.count →
    b.val + count.val ≤ g.count → supply.gather H x b d a count ⦃ r => Holds ρ r (gather g b.val h a.val count.val) ⦄

end Refine.LargeEngine
