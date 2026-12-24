import Refine.SeedEngineFirm.Statement.Fields
import Rust.SeedEngineSlots.Funs
/-! # The check of a firm program in one ring

The paragraph on checks in section 3 of specs/exact-robust.md, as far as check/slots.rs computes it. Rows, blocks, levels and
kept values are those of the engine. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last)
namespace Slots
variable {R T : Type} [CommRing R] (C : Field R T) (P : Plan) (t : Test)

/-! ## Rows -/
/-- The small lines and then the whole lines. -/
def order : List ℕ := nats t.small.val ++ nats t.whole.val
/-- The ring as line number k reads it, and the weights that this line and those before it take. -/
def ringAt (k : ℕ) : Checks R := if k < t.small.val.length then C.on (line P (order t)[k]!) else C.toChecks
def takesAt (k : ℕ) : ℕ := takes (ringAt C P t k) P (order t)[k]!
def before (k : ℕ) : ℕ := ((List.range k).map (takesAt C P t)).sum
/-- The weights from place i of a stream on, each times the factor of its line. -/
def weights (s : Tape) (i : ℕ) : Option (List R × ℕ) := (C.draw s (before C P t (order t).length) i).map fun a =>
  ((List.range (order t).length).flatMap fun k =>
    ((a.1.drop (before C P t k)).take (takesAt C P t k)).map (· * C.shift (line P (order t)[k]!).ring), a.2)
/-- Line number k, with the weights from its first one on. -/
def weighed (w : List R) (k : ℕ) : Line × List R := (line P (order t)[k]!, w.drop (before C P t k))
def smalls (w : List R) : List (Line × List R) := (List.range t.small.val.length).map (weighed C P t w)
def wholes (w : List R) : List (Line × List R) := (List.range' t.small.val.length t.whole.val.length).map (weighed C P t w)
/-- A star gives one whole product for each lane b of its second wire. The left factor sums the weights times the lanes that b meets. -/
def starLefts (x : ℕ → Vec) (l : Line × List R) : List R := l.1.form.star.toList.flatMap fun a =>
  let p := (C.lanes (x a.2.val)).length / 256
  (List.range (C.lanes (x a.2.val)).length).map fun b => ∑ i ∈ Finset.range l.1.count.val, rowWeight (C.on l.1) l i *
    ((if b % 256 + i % 256 < 256 then 1 else -1) * (C.lanes (x a.1.val)).getD (256 * (p * (i / 256) + b / 256) + (b % 256 + i % 256) % 256) 0)
/-- With no level the products of a small line count in Z. If stars stand apart, those of a line with a star alone do not. -/
def InRows (stars : Bool) (L : Line) : Prop := t.blocks.val = [] ∧ ¬ (stars ∧ L.form.star ≠ none ∧ L.form.products.val = [])
/-- What a small line gives to -Z in slot s. -/
def smallAt (x : Mem) (stars : Bool) (s : ℕ) (l : Line × List R) : R :=
  if InRows t stars l.1 ∧ l.1.dot = none ∧ inSlot s l then
    partsIn (C.on l.1) P x s l + ∑ i ∈ Finset.range l.1.count.val, rowWeight (C.on l.1) l i * row (C.on l.1) x l.1 i
  else smallIn (C.on l.1) P x s l
/-- The first point of a whole wire, and the places of Open in slot s. -/
def head (x : Mem) (a : Wire) : R := (C.values (x.points a.val)).getD 0 0
def lastsIn (s : ℕ) : List Last := t.lasts.val.filter (·.slot.val = s)
/-- The claim of slot s under the weights w, whose groups read the points now. -/
def claim (x : Mem) (w : List R) (stars : Bool) (s : ℕ) (now : ℕ → Vec) : Parts R :=
  let here := (smalls C P t w).filter (inSlot s)
  let all := (wholes C P t w).filter (inSlot s)
  let grouped := if t.blocks.val = [] then [] else here
  let starred := if t.blocks.val = [] ∧ ¬ stars then [] else here
  { xs := grouped.flatMap fun l => lefts (C.on l.1) now l
    ys := grouped.flatMap fun l => rights (C.on l.1) now l
    xw := starred.flatMap (starLefts C x.points) ++ (all.flatMap (lefts C.toChecks x.points) ++
      (here.flatMap (dotLefts C.toChecks x.points) ++ (lastsIn t s).map fun a => head C x a.mask))
    yw := starred.flatMap (starRights C.toChecks x.points) ++ (all.flatMap (rights C.toChecks x.points) ++
      (here.flatMap (dotRights C.toChecks x.points) ++ (lastsIn t s).map fun _ => 0))
    z := -((smalls C P t w).map (smallAt C P t x stars s) ++ (wholes C P t w).map (linearIn C.toChecks x s)).sum }

/-! ## The steps -/
/-- One claim for each slot, as a function of the points. -/
abbrev Claims (R : Type) := List ((ℕ → Vec) → Parts R)
def blocks (l : ℕ) : ℕ := (nats t.blocks.val)[l]!
def first (x : Mem) (stars : Bool) (s : Tape) (i : ℕ) : Option (Claims R × ℕ) :=
  (weights C P t s i).map fun w => ((List.range P.terms.slots.val).map (claim C P t x w.1 stars), w.2)
variable (σ : Claims R) (x : Mem)
/-- What sender j hands in at level l: the sum of the G_s, each with the weight at its slot over that at slot 0. -/
def values (l j : ℕ) : List R := (List.range (2 * blocks t l - 2)).map fun m => (σ.mapIdx fun s p =>
  ((p x.points).values C.toChecks (blocks t l)).getD m 0 *
    (C.weight P.terms P.parties.wide.val j s * Ring.inverse (C.weight P.terms P.parties.wide.val j 0))).sum
/-- All claims after a level with b blocks. Only slot 0 takes the kept values. -/
def next (b : ℕ) (apart : Bool) (kept : List R) (z : R) : Claims R := σ.mapIdx fun s p now =>
  (p (if apart then now else x.points)).next C.toChecks b apart (if s = 0 then kept else []) z
/-- The coin, and the claims after level l unless the coin is a node. -/
def fold (l : ℕ) (s : Tape) (i : ℕ) : Option (Option (Claims R) × ℕ) := (C.draw s 1 i).map fun a =>
  (if Meets C.nodes (a.1.getD 0 0) then none else
    some (next C σ x (blocks t l) (t.split && l == 0) (C.values (keptAt P x (nats t.levels.val)[l]!)) (a.1.getD 0 0)), a.2)
/-- The first entries of X and Y in slot s, and Z. -/
def left (s : ℕ) : R := σ[s]?.elim 0 fun p => ((p x.points).laid C.toChecks 1).X () 0
def right (s : ℕ) : R := σ[s]?.elim 0 fun p => ((p x.points).laid C.toChecks 1).Y () 0
def claimed (s : ℕ) : R := σ[s]?.elim 0 fun p => (p x.points).z
/-- The reply to a place of Open. -/
def opened (a : Last) : R := (C.values (shownAt P x a.place.val)).getD 0 0
/-- The part in slot s of the sum of x Y - Z, or of the rows if there is no place of Open. -/
def rowsAt (s : ℕ) : R := if t.lasts.val = [] then σ[s]?.elim 0 fun p => (p x.points).error C.toChecks
  else ((lastsIn t s).map fun a => opened C P x a * right C σ x s).sum - claimed σ x s
/-- The sum over the slots of weight times blind times part. -/
def blinded (j : ℕ) (blinds : List (Option Wire)) (part : ℕ → R) : R :=
  (blinds.mapIdx fun s b => b.elim 0 fun a => C.weight P.terms (preparers P) j s * (head C x a * part s)).sum
/-- The terms of sender j on the tested wires: each X - x, the sum of the rows and the gap of the ties. -/
def terms (j : ℕ) (gap : List R) : List R :=
  t.lasts.val.map (fun a => C.weight P.terms (preparers P) j a.slot.val * (head C x a.blind * (left C σ x a.slot.val - opened C P x a))) ++
    ((if t.rows.val = [] then [] else [blinded C P x j t.rows.val (rowsAt C P t σ x)]) ++
      if t.gap.val = [] then [] else [blinded C P x j t.gap.val (gap.getD · 0)])

/-! ## Rules on the plan -/
/-- The public vector u has this ring and count. -/
def Replied (u : ℕ) (ring : Ring) (count : ℕ) : Prop := u < P.publics.val.length ∧ (shown P u).ring = ring ∧ (shown P u).count.val = count
/-- The vectors of a line have its ring. They have its count, but for the wires of a star, the sides of a dot and, in a line with no slot, the linear wire,
which has one lane for each slot. A dot is all that its line multiplies, and stars lie modulo 2^n. -/
def LineOk (L : Line) : Prop := 0 < L.count.val ∧
  (∀ d ∈ L.dot, DotFits P L.ring d ∧ SideOk P L.ring d d.right ∧ L.count.val = d.rows.val * d.cols.val * d.outer.val ∧
    L.form.products.val = [] ∧ L.form.star = none ∧ L.parts.val = [] ∧ (L.wire = none ∨ L.public = none)) ∧
  (∀ a ∈ L.parts.val, IsWire P a.val L.ring L.count.val ∧ (node P a.val).slot.val < P.terms.slots.val ∧ L.parts.val.length < 32) ∧
  match L.slot with
  | some s => s.val < P.terms.slots.val ∧ FormOk P L.form L.ring L.count.val ∧ (L.form.star ≠ none → ∃ n, L.ring = .Z n) ∧
      (∀ a ∈ L.wire, IsWire P a.val L.ring L.count.val) ∧ ∀ u ∈ L.public, Replied P u.val L.ring L.count.val
  | none => L.count.val = 1 ∧ L.form.products.val = [] ∧ L.form.star = none ∧ L.wire = none ∧ L.public = none ∧
      ∃ a ∈ L.form.linear, IsWire P a.val L.ring P.terms.slots.val
/-- The line multiplies. -/
def Multiplies (L : Line) : Prop := L.dot ≠ none ∨ L.form.products.val ≠ [] ∨ L.form.star ≠ none
/-- The groups and the whole entries of slot s, with its last mask, end on one entry after the last level. -/
def Ends (s : ℕ) : Prop :=
  let on (l : List Usize) (f : ℕ → ℕ) := (((nats l).filter fun i => (line P i).slot.elim 0 (·.val) = s).map f).sum
  let products (i : ℕ) := (line P i).form.products.val.length
  (nats t.blocks.val).zipIdx.foldl (fun n b => if t.split ∧ b.2 = 0 then (upto n.1 b.1, upto n.2 b.1) else (0, C.pack * upto n.1 b.1 + upto n.2 b.1))
    (on t.small.val fun i => upto (line P i).count.val C.pack * products i,
      (on t.small.val fun i => starLanes P i + Check.joined P i) + (on t.whole.val fun i => (line P i).count.val * products i) + 1) = (0, 1)
/-- The rules that Program keeps. -/
structure TestOk : Prop where
  plan : Valid P.terms ∧ preparers P < 2 ^ P.terms.n.val ∧ P.parties.wide.val < 2 ^ P.terms.n.val ∧
    ∀ w < P.nodes.val.length, 0 < (node P w).count.val ∧ (node P w).count.val < cap
  ring : t.ring = C.whole
  small : ∀ i ∈ nats t.small.val, i < P.lines.val.length ∧ C.narrow (line P i).ring ∧ (line P i).slot ≠ none
  whole : ∀ i ∈ nats t.whole.val, i < P.lines.val.length ∧ (line P i).ring = C.whole ∧ (line P i).dot = none ∧ (line P i).parts.val = []
  lines : ∀ i ∈ order t, LineOk P (line P i)
  size : ((order t).map fun i => (line P i).count.val * ((line P i).form.products.val.length + 1) + starLanes P i + Check.joined P i).sum < cap
  counts : t.blocks.val.length ≤ 64 ∧ (∀ b ∈ nats t.blocks.val, 2 ≤ b ∧ b ≤ 8) ∧
    (t.blocks.val ≠ [] → (∃ i ∈ nats t.small.val, (line P i).form.products.val ≠ []) → blocks t 0 = 8) ∧
    (t.split = true → C.whole = .K ∧ 2 ≤ t.blocks.val.length ∧ blocks t 1 = 8)
  levels : t.levels.val.length = t.blocks.val.length ∧ ∀ l < t.blocks.val.length, (nats t.levels.val)[l]! < P.steps.val.length ∧
    ∃ o ∈ (step P (nats t.levels.val)[l]!).out, IsWire P o.val C.whole (2 * blocks t l - 2)
  lasts : (t.lasts.val.map (·.slot.val)).Pairwise (· < ·) ∧ (t.blocks.val = [] → t.lasts.val = []) ∧
    (t.blocks.val ≠ [] → ∀ i ∈ order t, Multiplies (line P i) → lastsIn t ((line P i).slot.elim 0 (·.val)) ≠ []) ∧
    ∀ a ∈ t.lasts.val, a.slot.val < P.terms.slots.val ∧ IsWire P a.mask.val C.whole 1 ∧ IsWire P a.blind.val C.whole 1 ∧
      a.place.val < P.steps.val.length ∧ ∃ u ∈ (step P a.place.val).public, IsShown P u.val C.whole 1
  ends : ∀ a ∈ t.lasts.val, Ends C P t a.slot.val
  blinds : ∀ l ∈ [t.rows.val, t.gap.val], (l = [] ∨ l.length = P.terms.slots.val) ∧ ∀ a, some a ∈ l → IsWire P a.val C.whole 1

/-! ## What the calls read -/
/-- All vectors of the lines, whose replies are no lane numbers, and the last masks, the factors of groups that wait, a kept wire, and the blinds and replies of the tally. -/
def RowsThere : Prop := (∀ a ∈ t.lasts.val, (x.points a.mask.val).There) ∧ ∀ i ∈ order t, let L := line P i
  (∀ w ∈ reads L.form ++ nats L.parts.val, (x.points w).There) ∧ (∀ a ∈ L.wire, (x.points a.val).There) ∧
  (∀ u ∈ L.public, (x.publics u.val).There ∧ ∀ l, x.publics u.val ≠ .lanes l) ∧ Fresh x L ∧ ∀ d ∈ L.dot, (x.points d.left.wire.val).There ∧ (x.points d.right.wire.val).There
def Waits (l : ℕ) : Prop := t.blocks.val ≠ [] ∧ (l = 0 ∨ (l = 1 ∧ t.split = true))
def Factor (w : ℕ) : Prop := ∃ i ∈ nats t.small.val, ∃ p ∈ (line P i).form.products.val, w = p.1.val ∨ w = p.2.val
def GroupsThere (l : ℕ) : Prop := Waits t l → ∀ w, Factor P t w → (x.points w).There
def KeptThere (l : ℕ) : Prop := (keptAt P x (nats t.levels.val)[l]!).There
def BlindsThere : Prop := (∀ a ∈ t.lasts.val, (shownAt P x a.place.val).There ∧ (x.points a.blind.val).There) ∧
  ∀ a, some a ∈ t.rows.val ++ t.gap.val → (x.points a.val).There

/-! ## How the code holds the claims -/
/-- The wire is a factor of a small line and has this group. -/
def HasGroup (w group : ℕ) : Prop :=
  Factor P t w ∧ w < P.nodes.val.length ∧ C.narrow (node P w).ring ∧ C.pack * group < (node P w).count.val
/-- c holds the claim p of a slot after l levels. -/
structure Side (l : ℕ) (c : check.Side T) (p : (ℕ → Vec) → Parts R) : Prop where
  fine : ∀ a ∈ c.z :: c.x.val ++ c.y.val ++ c.first.val ++ c.groups.weights.val, C.good a
  lengths : c.x.val.length = c.y.val.length ∧ c.x.val.length + C.pack * c.groups.entries.val.length < 2 ^ 48 ∧ c.others.val = []
  grouped : c.groups.size.val = upto c.groups.entries.val.length 8 ∧ c.groups.entries.val.length < cap ∧
    (c.groups.entries.val ≠ [] → Waits t l ∧ c.x.val ≠ []) ∧ ∀ e ∈ c.groups.entries.val, HasGroup C P t e.left.val e.group.val ∧
      HasGroup C P t e.right.val e.group.val ∧ (node P e.left.val).count = (node P e.right.val).count ∧
      e.weight.val < c.groups.weights.val.length
  first : c.first.val.length = if c.groups.entries.val ≠ [] ∧ l = 1 then 8 else 0
  main : ∀ x, (p x).xw = c.x.val.map C.el ∧ (p x).yw = c.y.val.map C.el ∧ (p x).z = C.el c.z ∧
    let once (v : List R) := if c.first.val = [] then v else blend (c.first.val.map C.el) (C.pack * c.groups.size.val) v
    (p x).xs = once (leftLanes C.toChecks C.el c.groups x) ∧ (p x).ys = once (rightLanes C.toChecks c.groups x)
/-- The same for all slots. A slot with a place of Open has entries. -/
def Sides (l : ℕ) (u : List (check.Side T)) (σ : Claims R) : Prop := u.length = P.terms.slots.val ∧ List.Forall₂ (Side C P t l) u σ ∧
  ∀ a ∈ t.lasts.val, ∀ d, u[a.slot.val]? = some d → d.x.val ≠ []

/-- The calls in one ring, whose claims the code holds under mk. A draw returns if the stream holds enough good strings. At a coin that is a
node all claims stay as they were. -/
def CallsOn (mk : alloc.vec.Vec (check.Side T) → check.slots.Sides) : Prop := ∀ t, TestOk C P t → ∀ s x, Stands P s x →
  (∀ st τ i without σ j, RowsThere P t x → Gives st τ i → first C P t x false τ i = some (σ, j) →
    check.slots.Spread.new P t s st without ⦃ c st' => (∃ v, c = mk v ∧ Sides C P t 0 v.val σ) ∧ Gives st' τ j ⦄) ∧
  (∀ (l : Usize) v σ, l.val < t.blocks.val.length → Sides C P t l.val v.val σ → GroupsThere P t x l.val →
    (∀ me : Usize, me.val < P.terms.n.val → check.slots.Spread.values (mk v) P t s l me ⦃ d => C.Holds d (values C P t σ x l.val me.val) ⦄) ∧
    ∀ st τ i r j, KeptThere P t x l.val → Gives st τ i → fold C P t σ x l.val τ i = some (r, j) →
      check.slots.Spread.fold (mk v) P t s l st ⦃ b c st' => Gives st' τ j ∧ match r with
        | some σ' => b = true ∧ ∃ v', c = mk v' ∧ Sides C P t (l.val + 1) v'.val σ'
        | none => b = false ∧ c = mk v ⦄) ∧
  (∀ v σ, Sides C P t t.blocks.val.length v.val σ →
    (∀ a ∈ t.lasts.val, check.slots.Spread.left (mk v) a.slot ⦃ d => C.Holds d [left C σ x a.slot.val] ⦄) ∧
    ∀ (me : Usize) gap y, me.val < P.terms.n.val → BlindsThere P t x → C.Holds gap y ∨ gap = .None ∧ y = [] →
      check.slots.Spread.terms (mk v) P t s me gap ⦃ d => C.Holds d (terms C P t σ x me.val y) ⦄) ∧
  ∀ (me : Usize) a y word w, me.val < P.terms.n.val → C.Holds a y ∨ a = .None ∧ y = [] → C.Holds word [w] →
    check.slots.sum P me a word ⦃ d => C.Holds d [C.weight P.terms (preparers P) me.val 0 * w + y.sum] ⦄

/-! ## All levels -/
/-- The digest of round r. -/
def view (views : Slice (Array U8 64#usize)) (r : ℕ) : Bytes := bytes (views.val.map (·.val))[r]!
/-- The coins of the weights, at step 0, and of the levels of check number c. -/
def coins (views : Slice (Array U8 64#usize)) (c step : ℕ) : Tape := coinsOf (view views (t.weighed.val + step)) c t.ring
/-- The claims after l levels, where a level whose coin is a node changes nothing. -/
def after (views : Slice (Array U8 64#usize)) (c : ℕ) (stars : Bool) : ℕ → Option (Claims R)
  | 0 => (first C P t x stars (coins t views c 0) 0).map (·.1)
  | l + 1 => (after views c stars l).bind fun σ => (fold C P t σ x l (coins t views c (l + 1)) 0).map (·.1.getD σ)
/-- A party's points in a test: Z before the first level, X and Y after the last one, what it has handed in, its parts and its terms. -/
structure Replay (R : Type) where
  (first x y : List R)
  levels : List (List R)
  (rows terms : List R)
def replay (σ : ℕ → Claims R) (j : ℕ) (gap : List R) : Replay R :=
  let each (f : ℕ → R) := (List.range P.terms.slots.val).map f
  let last := σ t.levels.val.length
  let entry (f : Parts R → List R) (s : ℕ) := last[s]?.elim 0 fun p => (f (p x.points)).getD 0 0
  ⟨each (claimed (σ 0) x), each (entry (·.xw)), each (entry (·.yw)), (List.range t.levels.val.length).map fun l => values C P t (σ l) x l j,
    each (rowsAt C P t last x), terms C P t last x j gap⟩
/-- No coin of a level is a node. -/
def Passed (views : Slice (Array U8 64#usize)) (c : ℕ) : Prop :=
  ∀ l < t.levels.val.length, ∀ a, C.draw (coins t views c (l + 1)) 1 0 = some a → ¬ Meets C.nodes (a.1.getD 0 0)


end Slots

/-- **The calls of check/slots.rs,** in K, F, the ring over p and the rings over 2^n. -/
def Spreads : Prop := Words64 → ∀ P, Slots.CallsOn fieldK P .K ∧ Slots.CallsOn fieldF P .F ∧ Slots.CallsOn fieldP P .P ∧
  ∀ n, 1 ≤ n → n ≤ 32 → Slots.CallsOn (fieldL (deg P) n) P .L

end Refine.SeedEngineFirm
