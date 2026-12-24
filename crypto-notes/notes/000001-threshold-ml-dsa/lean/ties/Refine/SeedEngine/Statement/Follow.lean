import Refine.SeedEngine.Statement.Build
/-! # The builder with residues modulo p, slots that follow, picks, dots and parts

Section 10 of specs/seed-engine.md. The calls on bits alone, on public vectors, notes and sums are those of Build. The others take
the forms below, which read the rings modulo p, the two switches follow and pack, and the name of the attempt in a run. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  Panel countOf afterOf ownersOf upto cuts roundsOf opening)

/-- The six rings, and those of whole values. -/
def Served (r : Ring) : Prop := PlainRing r ∨ r = .Short ∨ r = .P26
def Whole (r : Ring) : Prop := r = .K ∨ r = .F ∨ r = .P26

/-! ## Parts of calls -/
/-- Until follow, wires modulo q and over F lie in slot 0. -/
def slotOf (c : Program) (ring : Ring) : Usize := if c.follows = false ∧ (ring = .Residue ∨ ring = .F) then 0#usize else c.slot
def Here (c : Program) (w : Wire) : Prop := (wire c w).slot = slotOf c (wire c w).ring ∨ (wire c w).slot = c.slot
def unitOf (ring : Ring) : program.Unit :=
  if ring = .Short ∨ ring = .P26 then .Short else if ring = .Bit ∨ ring = .K then .Word else
    if ring = .Residue ∨ ring = .F then .String else Build.unitOf ring
def room (ring : Ring) (c : ℕ) : ℕ := if ring = .P26 then 26 * c else Build.room ring c
/-- The blocks of 16 bytes that len units fill. Four bytes hold three strings of ten bits. -/
def blocks (u : program.Unit) (len : ℕ) : ℕ := upto (if u = .Short then 4 * upto len 3 else if u = .Word then 8 * len else 4 * len) 16
def addRow (L : Line) (c : Program) : Program := { c with plan.lines := snoc c.plan.lines L }
/-- New wires, and their numbers. -/
def addNodes (l : List Node) : Makes (List Wire) := fun c =>
  ((List.range' c.plan.nodes.val.length l.length).map word, { c with plan.nodes := vec (c.plan.nodes.val ++ l) })
/-- The slot of a new wire, and then the further slots in a set. -/
def slotsOf (c : Program) (ring : Ring) (also : U32) : List Usize := slotOf c ring :: (listed also.val).map word
/-- A wire from the long streams, and the wires from the same pieces in further slots. They follow the wires of the last region that is neither apart nor a copy and has
their stream, family, unit, slots and name, or open a region with one copy for each further slot. -/
def drawnIn (u : Use) (family : Family) (ring : Ring) (count : Usize) (also : U32) (sealed := false) : Makes (List Wire) := fun c =>
  let G : Region := ⟨u, family, unitOf ring, slotOf c ring, also, c.«name», none, false, 0#usize, 0#usize⟩
  let old := c.plan.regions.val
  let r := (((List.range old.length).filter fun i => { old[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD old.length
  let all := if r < old.length then old else old ++ G :: (slotsOf c ring also).tail.map fun s => { G with slot := s, copy := some (word r) }
  addNodes ((slotsOf c ring also).mapIdx fun i s => ⟨ring, count, 0#usize, knows c family, false, s, sealed, .Drawn (word (r + i)) all[r]!.len⟩)
    (need { c with plan.regions := vec (all.mapIdx fun i H =>
      if r ≤ i ∧ i < r + (slotsOf c ring also).length then { H with len := word (H.len.val + room ring count.val) } else H) }
      (Admits c family ∧ 0 < count.val))
def drawn (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed := false) : Makes Wire := fun c =>
  (word c.plan.nodes.val.length, (drawnIn u family ring count 0#u32 sealed c).2)
def apart (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : Makes Wire := fun c =>
  addNode ⟨ring, count, 0#usize, 0#u32, false, slot, false, .Drawn (word c.plan.regions.val.length) 0#usize⟩ { c with
    plan.regions := snoc c.plan.regions ⟨u, .All, unitOf ring, slot, 0#u32, c.«name», copy, true, word (room ring count.val), 0#usize⟩ }
/-- An input or kept place: masks, the reply, and one wire for each mask. -/
def maskedIn (s : Step) (family : Family) (known also : U32) : Makes (List Wire) := fun c =>
  let a := drawnIn .Mask family s.ring s.count also false c
  let u := addShown s.ring s.count s.round false a.2
  let o := addNodes ((slotsOf c s.ring also).map fun k => ⟨s.ring, s.count, s.round, known, false, k, false, .Shown⟩) u.2
  (o.1, (addStep { s with mask := a.1.head?, «public» := some u.1, out := o.1.head?, also := vec (a.1.zip o.1).tail } o.2).2)
def masked (s : Step) (family : Family) (known : U32) : Makes Wire := fun c =>
  (word (c.plan.nodes.val.length + 1), (maskedIn s family known 0#u32 c).2)
def readyOf (c : Program) (f : Form) : ℕ := most ((formWires f).map fun w => (node c.plan w).ready.val)
def Shaped (c : Program) (f : Form) : Prop := ∀ w ∈ formWires f, let n := node c.plan w
  n.ring = (head c f).ring ∧ n.count = (head c f).count ∧ Here c (word w) ∧ n.slot = (head c f).slot ∧ n.sealed = false
/-- A place with its form and slot. It is packed if there are slots, packing is on, all preparers send, and it holds bits or residues,
where a kept place modulo q waits for follow. -/
def sent (c : Program) (s : Step) (f : Form) (slot : Usize) : Step :=
  { s with
    form := some f, slot := slot
    packed := if 1 < c.plan.terms.slots.val ∧ c.packs ∧ ¬ Whole s.ring ∧ (s.ring ≠ .Residue ∨ s.kind = .Open ∨ c.follows) ∧
      s.senders = c.plan.parties.preparers then some slot else none }
/-- The rule on the slot of a place. -/
def Lies (c : Program) (s : Step) : Prop := s.packed.isSome ∨ s.slot.val = 0 ∨ c.follows ∧ ¬ Whole s.ring
def sends (c : Program) (kind : Kind) (f : Form) (U : U32) (after : Usize) : Step :=
  sent c (bare (word (max (readyOf c f) after.val + 1)) kind (head c f).ring (head c f).count U) f (head c f).slot
def opened (f : Form) (U : U32) (after : Usize) (rule : ℕ) : Makes (Place × Public) := fun c =>
  let s := sends c .Open f U after
  let a := told s (need c (Shaped c f ∧ Panel c U (f.products.val ≠ []) ∧ Lies c s))
  (a.1, addLine s.ring s.count f none (some a.1.2) (some s.slot) rule a.2)
def entered (j : Usize) (ring : Ring) (count round : Usize) : Makes Wire :=
  masked (bare round (.Input j) ring count (one j)) (.Known j 0#u32) (one j)
/-- A form with one wire or none. -/
def lone (w : Option Wire) : Form := ⟨vec [], w, none⟩

/-! ## The calls of section 2 that change -/
def source (family : Family) (ring : Ring) (count : Usize) : Makes Wire := drawn .Source family ring count
def paired (count : Usize) : Makes (Wire × Wire) := fun c =>
  let a := apart .Source .Residue count 0#usize none c
  if c.slot.val = 0 then ((a.1, a.1), a.2) else
  let b := apart .Source .Residue count c.slot (some (word c.plan.regions.val.length)) a.2
  ((a.1, b.1), b.2)
def sourceInAll (count : Usize) : Makes (alloc.vec.Vec Wire) := fun c =>
  let a := (List.range c.plan.terms.slots.val).mapM (m := Makes)
    (fun s => apart .Source .K count (word s) (if 0 < s then some (word c.plan.regions.val.length) else none)) c
  (vec a.1, a.2)
def given (ring : Ring) (count ready : Usize) (known : U32) : Makes Wire := fun c =>
  addNode ⟨ring, count, ready, known, false, slotOf c ring, false, .Given⟩ (need c (known.val = 0 ∨ ring = .Bit))
def input (j : Usize) (ring : Ring) (count round : Usize) : Makes Wire := fun c =>
  entered j ring count round (need c (ring = .Bit ∨ ring = .Residue))
def «open» (f : Form) (U : U32) (after : Usize) : Makes Public := fun c => ((opened f U after 1 c).1.2, (opened f U after 1 c).2)
def loose (ring : Ring) (count v : Usize) (U : U32) (round : Usize) : Makes (Place × Wire) := fun c =>
  let a := drawn .Mask .All ring count true (need c ((ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0))
  let p := addStep { bare round (.Loose v) ring count U with mask := some a.1 } a.2
  ((p.1, a.1), p.2)
/-- The ties with this number are taken modulo p. -/
def ShortTie (P : Plan) (i : ℕ) : Prop := ∃ w ∈ (sides P i).head?, (node P w).ring = .Short
def modulusOf (P : Plan) : Factors → ℕ
  | .Direct i _ => if ShortTie P i.val then 1 else 0
  | .Given _ => 0
def numbers (j : Usize) (bits : List (Wire × U32)) (by' : Factors) (c : Program) : Program :=
  let m := modulusOf c.plan by'
  need { c with plan.numbers := snoc c.plan.numbers ⟨j, countOf c by', vec bits, by', word m⟩ }
    ((∀ i a, by' = .Direct i a → a.val < if m = 0 then q else 1021) ∧ j.val < 32 ∧ c.plan.parties.preparers.val.testBit j.val ∧
      (bits.map (·.2.val)).sum < 2 ^ (if m = 0 then 23 else 10) ∧
      ∀ b ∈ bits, (wire c b.1).ring = .Bit ∧ (wire c b.1).count = countOf c by' ∧ (wire c b.1).known.val.testBit j.val)

/-! ## The calls of section 10 -/
def follow (c : Program) : Program := { c with follows := true }
def pack (on : Bool) (c : Program) : Program := { c with packs := on }
def picks (count ready : Usize) : Makes Picks := addShown .Residue count ready true
def pick (l : List Wire) (by' : Picks) : Makes Wire := fun c =>
  let u := shown c.plan by'.val
  addNode ⟨.Bit, u.count, word (max u.ready.val (most (l.map fun x => (wire c x).ready.val))), 0#u32, false, c.slot, false, .Pick (vec l) by'⟩
    (need c (∀ x ∈ l, IsBits c x (wire c x).count))
/-- A kept place whose wire is also held in the slots of a set. -/
def keepIn (f : Form) (U : U32) (after : Usize) (also : U32) : Makes (alloc.vec.Vec Wire) := fun c =>
  let s := sends c .Kept f U after
  let a := maskedIn s .All 0#u32 also (need c (Shaped c f ∧ Panel c U (f.products.val ≠ []) ∧ Lies c s ∧ slotOf c s.ring = s.slot ∧
    (also.val = 0 ∨ also.val < 2 ^ c.plan.terms.slots.val ∧ ¬ also.val.testBit s.slot.val ∧ ¬ Whole s.ring)))
  (vec a.1, addLine s.ring s.count f a.1.head? none (some s.slot) 0 a.2)
def keep (f : Form) (U : U32) (after : Usize) : Makes Wire := fun c => (word (c.plan.nodes.val.length + 1), (keepIn f U after 0#u32 c).2)
/-- An open place on wires in distinct slots. -/
def openParts (l : List Wire) (U : U32) (after : Usize) : Makes Public := fun c =>
  let n := wire c l[0]!
  let round := word (max after.val (most (l.map fun x => (wire c x).ready.val)) + 1)
  let a := told { bare round .Open n.ring n.count U with form := some (lone l.head?), slot := n.slot, parts := vec l.tail }
    (need c (Panel c U False ∧ ¬ Whole n.ring ∧ (l.map fun x => (wire c x).slot).Nodup ∧ ∀ x ∈ l, (wire c x).ring = n.ring ∧
      (wire c x).count = n.count ∧ (wire c x).sealed = false ∧ (c.follows ∨ (wire c x).slot.val = 0)))
  (a.1.2, addRow ⟨n.ring, n.count, lone l.head?, none, some a.1.2, some n.slot, ruled 1, none, vec l.tail, 0#usize⟩ a.2)
def tieParts (l : List Wire) : Makes Tie := fun c =>
  (word c.plan.ties.val.length, need { c with plan.ties := snoc c.plan.ties (vec l) }
    (l ≠ [] ∧ ∀ w ∈ l, (wire c w).ring = (wire c l[0]!).ring ∧ ((wire c w).ring = .Residue ∨ (wire c w).ring = .Short)))

/-- The sizes of a dot lie in their range. -/
def Sized (c : Program) (d : Dot) : Prop := (∀ x ∈ [d.outer, d.rows, d.cols, d.inner], 0 < x.val ∧ x.val ≤ 2 ^ 20) ∧
  d.cols.val ≤ if (wire c d.left.wire).ring = .Bit then 256 else 26
/-- The lanes of a dot, and the round after which its wires and a linear part stand. -/
def lanes (c : Program) (d : Dot) : Usize := word (if Sized c d then d.rows.val * d.cols.val * d.outer.val else 1)
def dotReady (c : Program) (d : Dot) (a : Option Wire) : ℕ :=
  if Sized c d then most ((d.left.wire :: d.right.wire :: a.toList).map fun w => (wire c w).ready.val) else 0
/-- The rules on a dot and a linear part. -/
def Dotted (c : Program) (d : Dot) (a : Option Wire) : Prop :=
  let ring := (wire c d.left.wire).ring
  Sized c d ∧ (ring = .Bit ∨ ring = .Short) ∧
  (∀ w ∈ d.left.wire :: d.right.wire :: a.toList, (wire c w).ring = ring ∧ (wire c w).slot = c.slot ∧ (wire c w).sealed = false) ∧
  (∀ v ∈ [d.left, d.right], d.outer.val ∣ (wire c v.wire).count.val ∧ ∀ x ∈ [v.start, v.row, v.step], |x.val| ≤ 2 ^ 20) ∧
  ∀ w ∈ a, (wire c w).count = lanes c d
/-- The place of a dot. -/
def dotPlace (c : Program) (kind : Kind) (d : Dot) (a : Option Wire) (U : U32) (after : Usize) : Step :=
  let n := wire c d.left.wire
  sent c { bare (word (max (dotReady c d a) after.val + 1)) kind n.ring (lanes c d) U with dot := some d } (lone a) n.slot
def keepDot (d : Dot) (U : U32) (after : Usize) : Makes Wire := fun c =>
  let s := dotPlace c .Kept d none U after
  let a := masked s .All 0#u32 (need c (Dotted c d none ∧ Panel c U True ∧ Lies c s))
  (a.1, addRow ⟨s.ring, s.count, lone none, some a.1, none, some s.slot, ruled 0, some d, vec [], c.«name».1⟩ a.2)
def openDot (d : Dot) (a : Option Wire) (U : U32) (after : Usize) : Makes Public := fun c =>
  let s := dotPlace c .Open d a U after
  let u := told s (need c (Dotted c d a ∧ Panel c U True ∧ Lies c s))
  (u.1.2, addRow ⟨s.ring, s.count, lone a, none, some u.1.2, some s.slot, ruled 1, some d, vec [], c.«name».1⟩ u.2)

/-! ## The link under two moduli -/
/-- Party j has numbers under the modulus m, 0 for q and 1 for p. -/
def Deals (P : Plan) (j m : ℕ) : Prop := ∃ n ∈ P.numbers.val, n.owner.val % 32 = j ∧ n.modulus.val = m
def coin (after : ℕ) : Makes Place := fun c =>
  let a := source .All .K 1#usize c
  let b := opened (lone (some a.1)) c.plan.parties.narrow (word after) 8 a.2
  (b.1.1, b.2)
/-- nu and the bits of N for dealer j and the modulus m. -/
def firstSums (j m : ℕ) : Makes (ℕ × ℕ × Wire × Wire) := fun c =>
  let v := source (.Known (word j) 0#u32) (if m = 0 then .Residue else .Short) (word (if m = 0 then 9 else 20)) c
  let b := input (word j) .Bit (word (if m = 0 then 207 else 200)) 1#usize v.2
  ((j, m, v.1, b.1), b.2)
/-- The note and the bits of the quotients. -/
def secondSums (after : ℕ) (x : ℕ × ℕ × Wire × Wire) : Makes (ℕ × Sums) := fun c =>
  let note := told (bare (word (after + 2)) (.Note (word x.1)) (if x.2.1 = 0 then .Residue else .Short) (word (if x.2.1 = 0 then 9 else 20))
    (one (word x.1))) c
  let k := input (word x.1) .Bit (word (if x.2.1 = 0 then 387 else 620)) (word (after + 2)) note.2
  ((x.1, ⟨word x.2.1, x.2.2.1, x.2.2.2, note.1.1, k.1⟩), k.2)
/-- The list and the rows of the tree of dealer j. Its sums fill 11 words of leaves modulo q and 14 modulo p. -/
def dealer (after : ℕ) (all : List (ℕ × Sums)) (j : ℕ) : Makes Dealer := fun c =>
  let P := c.plan
  let sums := (all.filter (·.1 = j)).map (·.2)
  let own := (List.range P.numbers.val.length).filter fun l => (P.numbers.val[l]!).owner.val = j
  let d := Nat.clog 2 (64 * ((sums.map fun s => if s.modulus.val = 0 then 11 else 14).sum +
    (own.map fun l => upto (P.numbers.val[l]!).count.val 64 * (P.numbers.val[l]!).bits.val.length).sum))
  let r := word (after + 4)
  let list := entered (word j) .K (word (d * (d + 1))) r (need c ((own.map fun l => (P.numbers.val[l]!).count.val).sum ≤ 2 ^ 20))
  let left := given .K (word d) r 0#u32 list.2
  let right := given .K (word d) r 0#u32 left.2
  let claims := given .K (word d) r 0#u32 right.2
  let last := given .K P.terms.slots r 0#u32 claims.2
  (⟨word j, vec (own.map word), vec sums, word d, word P.steps.val.length, left.1, right.1, claims.1, last.1⟩,
    addLine .K 1#usize (lone (some last.1)) none none none 5
      (addLine .K (word d) ⟨vec [(left.1, right.1)], none, none⟩ (some claims.1) none (some 0#usize) 4 last.2))
def link (c : Program) : Program :=
  let after := afterOf c.plan
  let pairs := (ownersOf c.plan).flatMap fun j => ([0, 1].filter (Deals c.plan j)).map fun m => (j, m)
  let nu := pairs.mapM (m := Makes) (fun x => firstSums x.1 x.2) c
  let first := coin after nu.2
  let sums := nu.1.mapM (m := Makes) (secondSums after) first.2
  let second := coin (after + 2) sums.2
  let dealers := (ownersOf c.plan).mapM (m := Makes) (dealer after sums.1) second.2
  { dealers.2 with plan.link := some ⟨word after, .make 2#usize [first.1, second.1], vec dealers.1⟩ }

/-! ## The check in three rings -/
/-- The small ring, the check ring and the lanes of a group. -/
def rings : List (Ring × Ring × ℕ) := [(.Bit, .K, 256), (.Residue, .F, 11), (.Short, .P26, 26)]
section
variable (P : Plan) (among : List ℕ) (R : Ring × Ring × ℕ)
/-- Those of some lines that lie in a ring, their groups of products, and their whole products with those of dots. -/
def linesIn (ring : Ring) : List ℕ := among.filter fun i => (line P i).ring = ring
def groups : ℕ := ((linesIn P among R.1).map fun i => upto (line P i).count.val R.2.2 * (line P i).form.products.val.length).sum
def singles : ℕ := ((linesIn P among R.1).map fun i => (line P i).dot.elim 0 fun d => d.inner.val * d.outer.val).sum +
  ((linesIn P among R.2.1).map fun i => (line P i).count.val * (line P i).form.products.val.length).sum
def Splits : Prop := P.parties.folds ∧ R.2.1 = .K ∧ 64 ≤ upto (groups P among R) 8
/-- The block counts of section 5. -/
def eights : List ℕ :=
  let n := groups P among R
  let w := singles P among R
  let b := if n = 0 ∧ w < 8 then w + 1 else 8
  if P.parties.folds ∧ 0 < n + w then
    if Splits P among R then b :: 8 :: cuts 64 0 (R.2.2 * upto (upto n b) 8 + upto (upto (w + 1) b) 8)
    else b :: cuts 64 0 (R.2.2 * upto n b + upto (w + 1) b)
  else []
end
/-- The place of a level with b blocks. -/
def level (ring : Ring) (U : U32) (b round : ℕ) : Makes Place := fun c =>
  (word c.plan.steps.val.length, (masked (bare (word round) .Kept ring (word (2 * b - 2)) U) .All 0#u32 c).2)
def levels (ring : Ring) (U : U32) (l : List ℕ) (weighed : ℕ) : Makes (List Place) :=
  l.zipIdx.mapM fun b => level ring U b.1 (weighed + 1 + b.2)
/-- The last mask and the place that opens X, if there are levels. -/
def lastMask (ring : Ring) (U : U32) (l : List ℕ) (round : ℕ) : Makes (Option (Wire × Place)) := fun c =>
  if l = [] then (none, c) else
  let a := drawn .Mask .All ring 1#usize false c
  let p := told (bare (word round) .Open ring 1#usize U) a.2
  (some (a.1, p.1.1), p.2)
/-- The vector of ties with number i is tested in this check ring. -/
def Tests (P : Plan) (ring : Ring) (i : ℕ) : Prop := i < P.ties.val.length ∧ ring = if ShortTie P i then .P26 else .F
def everyLine (P : Plan) : List ℕ := List.range P.lines.val.length
/-- The levels, the last mask and the blinds of one ring of a batch, where the longest check has most levels. -/
def check (most : ℕ) (c : Program) (R : Ring × Ring × ℕ) : Program :=
  let P := c.plan
  let l := eights P (everyLine P) R
  let places := levels R.2.1 P.parties.wide l P.weighed.val c
  let last := lastMask R.2.1 P.parties.narrow l (P.weighed.val + most + 1) places.2
  let rows := if l ≠ [] then 2 else if linesIn P (everyLine P) R.1 ++ linesIn P (everyLine P) R.2.1 = [] then 0 else 1
  let tested := rows + if ∃ i, Tests P R.2.1 i then 1 else 0
  let far := rows = 1 ∨ ∃ i, Tests P R.2.1 i ∧ ∃ w ∈ sides P i, 0 < (node P w).slot.val
  if tested = 0 then last.2 else
  let count := word (tested * (allTargets P).length)
  let a := drawn .Blind .All R.2.1 count false last.2
  let b := (List.range' 1 (if far then P.terms.slots.val - 1 else 0)).mapM (m := Makes)
    (fun s => apart .Blind R.2.1 count (word s) (some (word (a.2.plan.regions.val.length - 1)))) a.2
  { b.2 with plan.folds := snoc b.2.plan.folds ⟨R.2.1, vec ((linesIn P (everyLine P) R.1).map word),
      vec ((linesIn P (everyLine P) R.2.1).map word), P.weighed, vec (l.map word), vec places.1, decide (Splits P (everyLine P) R), last.1,
      word tested, a.1, vec b.1, vec [], false⟩ }
/-- The lines with no dot. The place of a dot comes after its wires. -/
def formed (c : Program) : List Line := c.plan.lines.val.filter (·.dot = none)
def weigh (c : Program) : Program :=
  need { c with plan.weighed := word (max (max 1 (most ((c.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))
      (most ((formed c).map fun L => readyOf c L.form))) }
    (∀ L ∈ formed c, Shaped { c with slot := L.slot.getD 0#usize } L.form)
def checked (c : Program) : Program := rings.foldl (check (most (rings.map fun R => (eights c.plan (everyLine c.plan) R).length))) c
/-- Regions follow each other in their stream, and a copy starts where its original does. -/
def placed (l : List Region) : List Region := l.foldl (init := []) fun done G => done ++ [{ G with start := (G.copy.elim
  (word (((done.filter fun H => H.copy = none ∧ H.stream = G.stream).map fun H => blocks H.unit H.len.val).sum)) fun i => done[i.val]!.start) }]
/-- The places of the rounds from 1 to n. -/
def filed (P : Plan) (n : ℕ) : alloc.vec.Vec (alloc.vec.Vec Usize) := vec ((List.range' 1 n).map fun r =>
  vec (((List.range P.steps.val.length).filter fun p => (step P p).round.val = r).map word))
/-- A batch has under 65,535 rounds, and under 256 on slots. -/
def ending (c : Program) : Program :=
  need { c with plan.regions := vec (placed c.plan.regions.val), plan.rounds := filed c.plan (roundsOf c) }
    ((c.plan.terms.slots.val = 1 ∧ roundsOf c < 65535 ∨ roundsOf c < 256) ∧ c.plan.folds.val ≠ [])
def closed (c : Program) : Program := ending (checked (weigh (if c.plan.ties.val ≠ [] then link (opening c) else opening c)))
/-- The program has follow, residues modulo p, zeros, a pick, dots, places or ties in two or more parts, masks in further slots or
ties above slot 0. -/
def Later (c : Program) : Prop := c.follows ∨
  (∃ x ∈ c.plan.nodes.val, x.ring = .Short ∨ x.ring = .P26 ∨ x.op = .Zero ∨ ∃ l u, x.op = .Pick l u) ∨
  (∃ s ∈ c.plan.steps.val, s.dot ≠ none ∨ s.parts.val ≠ [] ∨ s.also.val ≠ []) ∨ (∃ t ∈ c.plan.ties.val, 1 < t.val.length) ∨
  ∃ i, Tests c.plan .F i ∧ ∃ w ∈ sides c.plan i, 0 < (node c.plan w).slot.val
/-- On slots such a program has no loose place, and neither has one with a list of picks or a form that is left out of its bundle. -/
def LooseApart (c : Program) : Prop :=
  c.plan.terms.slots.val = 1 ∨ (∀ s ∈ c.plan.steps.val, ∀ v, s.kind ≠ .Loose v) ∨ ¬ Later c ∧ ¬ Build.Unpacked c.plan
/-- The plan of a batch, or none if a rule is broken. Under each modulus ties need numbers, and numbers need ties. -/
def finish (c : Program) : Option Plan :=
  if c.refused = false ∧ c.plan.run = false ∧ ((∃ i, Tests c.plan .F i) ↔ ∃ j, Deals c.plan j 0) ∧
    ((∃ i, Tests c.plan .P26 i) ↔ ∃ j, Deals c.plan j 1) ∧ (closed c).refused = false ∧ LooseApart c then some (closed c).plan else none

end Refine.SeedEngine.Batch.Full
