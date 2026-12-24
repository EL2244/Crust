import Refine.SeedEngineFirm.Statement.Small
import Refine.SeedEngineFirm.Statement.Slots
import Refine.SeedEngineFirm.Statement.Trace
import Refine.SeedEngineFirm.Statement.Layout
/-! # Sums and rows of the search

The paragraph on forms in section 5 of specs/exact-robust.md. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (Gives read)
open seed_engine.program.firm (Test Last Summed Tallied)
namespace Dispute

/-! ## Wires and places -/
section Plan
variable (P : Plan)
/-- The mask, the wire and the reply of a place that has all three. -/
def masked (s : Step) : Option (ℕ × ℕ × ℕ) := s.mask.bind fun a => s.out.bind fun o => s.public.map fun u => (a.val, o.val, u.val)
/-- All wires that replies give, each with its mask and its reply. -/
def given : List (ℕ × ℕ × ℕ) := P.steps.val.flatMap fun s => (masked s).toList.flatMap fun a =>
  a :: s.also.val.map fun b => (b.1.val, b.2.val, a.2.2)
/-- The mask and the reply of a shown wire, and the wire and the reply of a mask. -/
def shownOf (w : ℕ) : Option (ℕ × ℕ) := ((given P).filter (·.2.1 = w)).getLast?.map fun a => (a.1, a.2.2)
def maskOf (w : ℕ) : Option (ℕ × ℕ) := ((given P).filter (·.1 = w)).getLast?.map (·.2)
/-- The place of a line, by its wire or else by its reply, and the line of a place. -/
def placeOf (i : ℕ) : Option ℕ := ((List.range P.steps.val.length).filter fun p => match (line P i).wire with
  | some w => ∃ a ∈ masked (step P p), a.2.1 = w.val
  | none => masked (step P p) = none ∧ (line P i).public ≠ none ∧ (step P p).public = (line P i).public).getLast?
def lineOf (p : ℕ) : Option ℕ := ((List.range P.lines.val.length).filter (placeOf P · = some p)).getLast?
/-- A wire is basic if it is drawn or a value of a set, or the low bit of such a wire. -/
def Basic (w : ℕ) : Prop :=
  let a := match (node P w).op with
    | .Low a => a.val
    | _ => w
  (∃ r i, (node P a).op = .Drawn r i) ∨ ∃ U, (node P a).op = .OfSet U
/-- The owners of a vector of ties, and whether it lies in a check ring with no sum place. -/
def owners (i : ℕ) : ℕ := (P.numbers.val.filter fun n => ∃ j a, n.factors = .Direct j a ∧ j.val = i).foldl (fun U n => U ||| 2 ^ n.owner.val) 0
def Direct (i : ℕ) (ring : Ring) : Prop := gapRing (modOf P i) = ring ∧ ∀ a ∈ summed P, a.tie.val ≠ i
/-- The owners and slots at which a part of the gap can lie. -/
def gaps (ring : Ring) : List (ℕ × ℕ) := (List.range P.terms.n.val ×ˢ List.range P.terms.slots.val).filter fun a =>
  (a.2 = 0 ∧ ∃ n ∈ P.numbers.val, n.owner.val = a.1 ∧ gapRing n.modulus.val = ring) ∨
    ∃ i < P.ties.val.length, Direct P i ring ∧ owners P i = 2 ^ a.1 ∧ ∃ w ∈ sides P i, (node P w).slot.val = a.2
/-- The lanes of all sum places that both members of a pair send, each with the number of its place in the list. -/
def shared (pair : ℕ) : List (ℕ × ℕ) := (summed P).zipIdx.flatMap fun a =>
  if (step P a.1.place.val).senders.val &&& pair = pair then (List.range (step P a.1.place.val).count.val).map (a.2, ·) else []
/-- The ends of the parts of a cut. -/
def cuts (a b : ℕ) : List ℕ := let n := min 81 (b - a); (List.range (n + 1)).map fun k => a + (b - a) * k / n
end Plan

/-! ## Sums -/
/-- A lane of a wire, or a carried value. -/
inductive At
  | lane (w i : ℕ)
  | carried (n : ℕ)
/-- Terms with factors, and a constant. -/
structure Sum (R : Type) where
  terms : List (At × R)
  constant : R
/-- What both sides read of a batch: the plan, the public vectors, the name, the digests, how the signing layer reads given wires, and the
weights and exponents of the link. -/
structure Seen where
  P : Plan
  x : Mem
  rid : Bytes
  views : ℕ → Bytes
  reads : ℕ → ℕ → List (At × ℕ) × ℕ
  link : Option (Linked × (ℕ → Expo))
/-- The same with the number of a test, its weights and its coins. -/
structure View (R : Type) extends Seen where
  test : ℕ
  w : List R
  z : ℕ → R

variable {R T : Type} [CommRing R] (C : Dead R T) (v : View R)
def View.t : Test := (tallies v.P)[0]!.tests.val[v.test]!
/-- The lines with their weights, each with the ring as it reads it. -/
def lines : List (Checks R × Line × List R) := (List.range (Slots.order v.t).length).map fun k =>
  (Slots.ringAt C.toField v.P v.t k, Slots.weighed C.toField v.P v.t v.w k)
/-- The factor of row i of a line. -/
def factor (l : Checks R × Line × List R) (i : ℕ) : R := l.2.1.dot.elim (rowWeight l.1 l.2 i) fun d =>
  let e := i / d.outer.val; let (r, c) := if Swaps d C.pack then (e % d.cols.val, e / d.cols.val) else (e / d.cols.val, e % d.cols.val)
  l.2.2.getD (r * d.outer.val + i % d.outer.val) 0 * C.basis ^ c
/-- The lanes of a line in the order of a sum, where a dot goes by row, column and lane as the check reads it. -/
def cells (L : Line) : List ℕ := L.dot.elim (List.range L.count.val) fun d => let e := asRead d C.pack
  (List.range (e.rows.val * e.cols.val)).flatMap fun n => (List.range d.outer.val).map (laneOf d C.pack (n / e.cols.val) (n % e.cols.val))
/-- The claim p after l levels, and the factor of entry k of X or Y after the last one, among g lanes of groups and n whole entries. -/
def folded (p : Parts R) : ℕ → Parts R
  | 0 => p
  | l + 1 => (folded p l).next C.toChecks (Slots.blocks v.t l) (v.t.split && l == 0) [] (v.z l)
def reach (g n k : ℕ) : R :=
  let one (a len : ℕ) : List R := (List.range' a len).map fun i => if i = k then 1 else 0
  (folded C v ⟨one 0 g, one 0 g, one g n, one g n, 0⟩ v.t.levels.val.length).xw.getD 0 0
/-- X (left) or Y of slot s after the last level. -/
def side (left : Bool) (s : ℕ) : Sum R :=
  let here := (lines C v).filter fun l => inSlot s l.2
  let products (whole : Prop) := (here.filter fun l => IsWhole l.2.1.ring ↔ whole).flatMap fun l => l.2.1.form.products.val.map (l, ·)
  let dots := here.filterMap fun l => l.2.1.dot.map fun d => (l.2.2, asRead d C.pack)
  let upTo {α : Type} (l : List α) (size : α → ℕ) (k : ℕ) := ((l.take k).map size).sum
  let wide (a : (Checks R × Line × List R) × Wire × Wire) := width a.1.1 a.1.2.1
  let size (a : List R × Dot) := a.2.inner.val * a.2.outer.val
  let g := ((products False).map wide).sum
  let n := ((products True).map wide).sum
  let lanes (first : ℕ) (whole : Prop) := (products whole).zipIdx.flatMap fun a => (List.range a.1.1.2.1.count.val).map fun i =>
    (first + upTo (products whole) wide a.2 + i, At.lane (if left then a.1.2.1 else a.1.2.2).val i, if left then factor C a.1.1 i else 1)
  let joined := dots.zipIdx.flatMap fun a => let d := a.1.2; let o := d.outer.val; let u := if left then d.left else d.right
    (List.range ((if left then d.rows else d.cols).val * d.inner.val)).flatMap fun k =>
      (entryOf u ((node v.P u.wire.val).count.val / o) (k / d.inner.val) (k % d.inner.val)).toList.flatMap fun e => (List.range o).map fun i =>
        (g + n + upTo dots size a.2 + k % d.inner.val * o + i, At.lane u.wire.val (e * o + i),
          if left then a.1.1.getD (k / d.inner.val * o + i) 0 else C.basis ^ (k / d.inner.val))
  let rest := n + (dots.map size).sum
  let last := if left then (Slots.lastsIn v.t s).map fun a => (g + rest, At.lane a.mask.val 0, (1 : R)) else []
  ⟨(lanes 0 False ++ lanes g True ++ joined ++ last).map fun a => (a.2.1, a.2.2 * reach C v g (rest + 1) a.1), 0⟩
/-- Z of slot s before the first level. -/
def claim (s : ℕ) : Sum R :=
  let on (l : Checks R × Line × List R) (sign : R) (a : Wire) := (cells C l.2.1).map fun i => (At.lane a.val i, sign * factor C l i)
  ⟨(lines C v).flatMap fun l => let L := l.2.1
    if L.slot = none then L.form.linear.toList.map fun a => (At.lane a.val s, -l.2.2.getD 0 0) else
      (L.parts.val.filter fun a => (node v.P a.val).slot.val = s).flatMap (on l (-1)) ++
        if inSlot s l.2 then L.form.linear.toList.flatMap (on l (-1)) ++ L.wire.toList.flatMap (on l 1) else [],
  (((lines C v).filter fun l => l.2.1.slot ≠ none ∧ inSlot s l.2).map fun l => l.2.1.public.elim 0 fun u =>
    ((cells C l.2.1).map fun i => factor C l i * C.lane l.2.1.ring (v.x.publics u.val) i).sum).sum⟩
/-- The lanes that lane i of a sum of bits reads, and its constant, unless the wire is basic, given or shown. -/
def down (P : Plan) (x : Mem) (w i : ℕ) : Option (List (ℕ × ℕ) × Bool) :=
  let bit (u : Public) : Bool := (x.publics u.val).ks.getD i 0 = 1
  let all (a : Wire) (first count : ℕ) := (List.range' first count).map (a.val, ·)
  match (node P w).op with
  | .Xor a b => some ([(a.val, i), (b.val, i)], false)
  | .Not a => some ([(a.val, i)], true)
  | .And a u => some (if bit u then [(a.val, i)] else [], false)
  | .Flip a u => some ([(a.val, i)], bit u)
  | .Sum l one => some (l.val.map (·.val, i), one)
  | .Concat l => some ((l.val.flatMap fun a => all a.1 a.2.1.val a.2.2.val)[i]?.toList, false)
  | .Pick l u => some ((l.val.flatMap fun a => all a 0 (node P a.val).count.val)[(x.publics u.val).ns.getD i 0]?.toList, false)
  | .Zero => some ([], false)
  | _ => none
/-- All lanes at the end of this descent through wires under n, with repeats, and the count of constants that are one. -/
def leaves (P : Plan) (x : Mem) : ℕ → ℕ × ℕ → List (ℕ × ℕ) × ℕ
  | 0, _ => ([], 0)
  | n + 1, a => (down P x a.1 a.2).elim ([a], 0) fun d =>
    (d.1.flatMap fun b => (leaves P x n b).1, d.2.toNat + (d.1.map fun b => (leaves P x n b).2).sum)
/-- A lane of a sum of bits, by falling numbers and with pairs cancelled. -/
def unfolded (w i : ℕ) : Sum R :=
  let l := leaves v.P v.x (w + 1) (w, i)
  ⟨((l.1.dedup.filter fun a => Odd (l.1.count a)).mergeSort fun a b => toLex b ≤ toLex a).map fun a => (.lane a.1 a.2, 1), (l.2 % 2 : ℕ)⟩
/-- A number as a small value. -/
def small (a : ℕ) : R := C.ofCoords [a]
/-- Lane i of a wire that is neither basic nor shown. -/
def expand (w i : ℕ) : Option (Sum R) :=
  let n := node v.P w
  let ofK (l : List K) := C.values (.k l)
  if n.op ≠ .Given then if n.ring = .Bit ∧ shownOf v.P w = none then some (unfolded v w i) else none
  else if v.P.own_wires.val ≤ w then v.link.bind fun y => v.P.link.bind fun L =>
    (Trace.lane v.P y.1 (v.views (L.after.val + 3)) y.2 v.x w i).map fun s =>
      ⟨s.1.flatMap fun a => (ofK a.2).mapIdx fun k f => (.lane a.1 k, f), (ofK [s.2]).getD 0 0⟩
  else if IsWhole n.ring then none
  else match (summed v.P).find? fun a => (sides v.P a.tie.val).head? = some w with
    | some a => some ⟨[(.lane a.mu.val i, 1)], C.lane .Residue (shownAt v.P v.x a.place.val) i⟩
    | none => let l := (v.reads w i).1; let far (a : At × ℕ) : Bool := match a.1 with | .carried _ => true | _ => false
      some ⟨(l.filter (!far ·) ++ l.filter far).map fun a => (a.1, small C a.2), small C (v.reads w i).2⟩
/-- The weight Λ of lane l of a vector of ties. -/
def tieWeight (i l : ℕ) : R := v.link.elim 0 fun y => C.join (y.1.weights[i]!.map (·[l]!))
/-- The part in slot s of ν + e of owner a, less the sides of its ties with no sum place. -/
def gap (a s : ℕ) : Sum R :=
  let sums := if s = 0 then ((dealers v.P).filter (·.owner.val = a)).flatMap fun d =>
    d.sums.val.filter fun u => gapRing u.modulus.val = C.whole else []
  ⟨sums.flatMap (fun u => (List.range (node v.P u.nu.val).count.val).map fun k => (.lane u.nu.val k, C.basis ^ k)) ++
    ((List.range v.P.ties.val.length).filter fun i => Direct v.P i C.whole ∧ owners v.P i = 2 ^ a).flatMap fun i =>
      (sides v.P i).zipIdx.flatMap fun u => if (node v.P u.1).slot.val = s then (List.range (node v.P u.1).count.val).map fun k =>
        (.lane u.1 k, -tieWeight C v i (tiedBefore v.P i u.2 + k)) else [],
    sums.getLast?.elim 0 fun u => C.join (residues u.modulus.val (replyAt v.P v.x u.gaps.val))⟩
/-- The sum with this kind and these numbers, if there is one. -/
def sumOf (kind a b : ℕ) : Option (Sum R) :=
  if kind ≤ 1 then if Slots.lastsIn v.t a = [] then none else some (side C v (kind = 0) a)
  else if kind = 2 then if a < v.P.terms.slots.val then some (claim C v a) else none
  else if kind = 3 then
    if a < v.P.nodes.val.length ∧ b < (node v.P a).count.val ∧ classOf (node v.P a).ring = C.cls ∧ ¬ Basic v.P a then expand C v a b else none
  else if kind = 4 then if a < v.P.terms.n.val ∧ b < v.P.terms.slots.val ∧ v.link.isSome then some (gap C v a b) else none
  else if kind = 5 ∧ a < (summed v.P).length ∧ C.whole = .F ∧ v.link.isSome then let u := (summed v.P)[a]!
    some ⟨(List.range (node v.P u.mu.val).count.val).map fun k => (.lane u.mu.val k, tieWeight C v u.tie.val k), 0⟩
  else none

/-! ## Rows -/
/-- The pairs of factors of row i of a line, and its linear parts, each with its lane, whether it is subtracted, and its slot. -/
def pairs (P : Plan) (L : Line) (i : ℕ) : List ((ℕ × ℕ) × ℕ × ℕ) :=
  L.form.products.val.map (fun p => ((p.1.val, i), p.2.val, i)) ++ L.dot.toList.flatMap fun d =>
    let o := d.outer.val; let e := i / o
    let entry (u : program.View) (r b : ℕ) := (entryOf u ((node P u.wire.val).count.val / o) r b).map fun k => (u.wire.val, k * o + i % o)
    (List.range d.inner.val).filterMap fun b => (entry d.left (e / d.cols.val) b).bind fun y => (entry d.right (e % d.cols.val) b).map (y, ·)
def linear (P : Plan) (L : Line) (i : ℕ) : List ((ℕ × ℕ) × Bool × ℕ) :=
  let s := L.slot.elim 0 (·.val)
  L.form.linear.toList.flatMap (fun a => (List.range (if L.slot = none then (node P a.val).count.val else 1)).map fun k =>
    ((a.val, i + k), false, s + k)) ++ L.parts.val.map (fun a => ((a.val, i), false, (node P a.val).slot.val)) ++
    L.wire.toList.map fun a => ((a.val, i), true, s)
/-- The lanes that the row reads. -/
def reads (P : Plan) (L : Line) (i : ℕ) : List (ℕ × ℕ) := (pairs P L i).flatMap (fun p => [p.1, p.2]) ++ (linear P L i).map (·.1)
/-- The part of the row in slot s, from values c on these lanes, with no reply. -/
def partOf (P : Plan) (L : Line) (i : ℕ) (c : List R) (s : ℕ) : R :=
  let n := (pairs P L i).length
  (if L.slot.elim 0 (·.val) = s then ∑ k ∈ Finset.range n, c.getD (2 * k) 0 * c.getD (2 * k + 1) 0 else 0) +
    ((linear P L i).mapIdx fun k a => if a.2.2 = s then (if a.2.1 then -1 else 1) * c.getD (2 * n + k) 0 else 0).sum
/-- The term of the row under factors by slot: its parts, less the reply of an open place. -/
def rowTerm (L : Line) (i : ℕ) (c factors : List R) : R := (factors.mapIdx fun s f => f * (partOf v.P L i c s -
  if L.slot.elim 0 (·.val) = s then L.public.elim 0 fun u => C.lane L.ring (v.x.publics u.val) i else 0)).sum
/-- The form less the mask at the place of a line, in slot s. -/
def formOf (L : Line) (i : ℕ) (c : List R) (s : ℕ) : R := partOf v.P L i c s +
  if L.slot.elim 0 (·.val) = s then (L.wire.bind fun a => shownOf v.P a.val).elim 0 fun a => C.lane L.ring (v.x.publics a.2) i else 0
/-- All rows, each with the number of its line in the list and its lane. -/
def rows : List (ℕ × ℕ) := (Slots.order v.t).zipIdx.flatMap fun a => (List.range (line v.P a.1).count.val).map (a.2, ·)

end Dispute
end Refine.SeedEngineFirm
