import Aggregate.Circuit.Statement.Fidelity.Instance
import Aggregate.Circuit.Statement.Fidelity.Exact
import Aggregate.High.Statement.Circuit
import Aggregate.RingForm.Statement.Circuit
import Aggregate.Unregistered.Statement.Circuit
import Aggregate.Trees.Statement.Node
/-! # Runs the three tests on the term lists

The theorems on the circuits of the two-layer forms and of trees take that tests pass on the term lists and placements of
their systems. This program evaluates those tests, on the definitions that the premises read, and then plants faults that
the tests must refuse. A further test finds that each list holds nothing beside the recording. It is a test and no proof.

The folder holds, for each small system byte B, the term list B.trw (section 6 of specs/aggregate-proof-system.md) and
the placement B.place: six arrays (free words, calls, AND slots, rows, groups, linear rows), each a count and then its
entries, all as 64-bit little-endian words. The fast system B + 2 shares both files. For trees, middleN.trw holds
the join and the wrap of the size class N, with joinN.place and wrapN.place. -/
open Aggregate Aggregate.Iop Fidelity Fidelity.Tie

def word (b : ByteArray) (i : Nat) : Nat :=
  (List.range 8).foldr (fun k r => 256 * r + (b.get! (8 * i + k)).toNat) 0

def placement' (b : ByteArray) : Option Cert := Id.run do
  let mut i := 0
  let mut ps : Array (Array Nat) := #[]
  for _ in [0:6] do
    if 8 * i + 8 > b.size || 8 * (i + 1 + word b i) > b.size then return none
    ps := ps.push ((Array.range (word b i)).map fun k => word b (i + 1 + k))
    i := i + 1 + word b i
  return if 8 * i = b.size then some ⟨ps[0]!, ps[1]!, ps[2]!, ps[3]!, ps[4]!, ps[5]!⟩ else none

/-- Faults in the placement and in the recording. -/
def faults (P : Cert) (s : Sh Q) : List (String × Cert × Sh Q) :=
  let first {α : Type} (l : List (Nat × α)) : Nat := (l.map (·.1)).headD 0
  [("row moved", { P with row := P.row.modify (first s.plain) (· ^^^ 16) }, s),
   ("group moved", { P with group := P.group.modify (first s.grp) (· ^^^ 1) }, s),
   ("linear row moved", { P with lin := P.lin.modify (first s.lin) (· ^^^ 1) }, s),
   ("call outside its banks", { P with unit := P.unit.set! (s.ran.headD 0) (2 ^ 30) }, s),
   ("AND slot moved", { P with and := P.and.set! 0 0 }, s),
   ("coefficient", P, { s with lin := s.lin.modifyHead fun r => (r.1, r.2.modifyHead fun t => (t.1, t.2 + 1)) }),
   ("term dropped", P, { s with lin := s.lin.modifyHead fun r => (r.1, r.2.tail) }),
   ("term added", P, { s with plain := s.plain.modifyHead fun r => (r.1, (0, 1) :: r.2.1, r.2.2) }),
   ("factors swapped", P, { s with grp := s.grp.modifyHead fun g => (g.1, g.2.1.map Prod.swap, g.2.2) }),
   ("row left open", P, { s with pend := [[]] })]

/-- Faults in the first term of one of the inner proof's tables. -/
def spoiled (L : Terms) (ty : Nat) : List Terms :=
  let k := L.terms.findIdx (·.ty = ty)
  [fun t => { t with len := t.len - 1 }, fun t => { t with r0 := t.r0 ^^^ 1 }, fun t => { t with c0 := t.c0 ^^^ 1 },
    fun t : Term => { t with coef := t.coef + 2 }].map fun f => { L with terms := L.terms.modify k f }

/-- The definitions that the premise of one two-layer form reads. -/
structure Tests where
  pairs : List (Nat × Nat)
  wanted : Unit → List (Nat × List Stack.Want)
  lays : List (Nat × Lay)
  recording : Nat → Sh Q
  tie : Nat → List UInt8 → Cert → Sh Q → Bool
  tables : List Stack.Want → Nat → Nat → List UInt8 → Bool
  small : Nat → Bool

/-- The salt of the table of matrices for unregistered keys, as the build fixes it. -/
def tableSalt : List Nat := [7048132957655204542, 17474300588860352656, 13633248509176334265, 14498002123531039607,
  12002783651135655682, 14763913741280315808, 18269248724196326650]

def ringWanted (_ : Unit) := Inner.pinnedClasses.map fun c => (c.1.n, Stack.wants c.2)

def forms : List Tests :=
  [⟨Mod.Fidelity.All.pairs, fun _ => Mod.pinnedClasses.map fun c => (c.1.n, Stack.wants c.2), Mod.Fidelity.Tie.lays,
    Mod.Fidelity.All.recording ops Q.limb, Mod.Fidelity.Tie.tie, Mod.Fidelity.End.stackTest, Mod.Fidelity.Built.small⟩,
   ⟨[(61, 63), (93, 95)], ringWanted, High.Rec.lays, High.Rec.recording ops Q.limb, High.Rec.tie, High.stackTest,
    High.Rec.small⟩,
   ⟨All.ringBytes, ringWanted, RingForm.Rec.lays, RingForm.Rec.recording ops Q.limb, RingForm.Rec.tie, RingForm.Rec.stackTest,
    RingForm.Rec.small⟩,
   ⟨All.Any.bytes, fun _ => Inner.Any.pinnedClasses.map fun c => (c.1.n, Stack.Any.wants c.2), Tie.Any.lays,
    All.Any.recording ops Q.limb tableSalt, Tie.Any.tie, Stack.Any.test, Built.Any.small tableSalt⟩]

def load (dir list place : String) : IO (List UInt8 × Cert) := do
  let some P := placement' (← IO.FS.readBinFile s!"{dir}/{place}.place") | throw (IO.userError s!"{place}.place is malformed")
  return ((← IO.FS.readBinFile s!"{dir}/{list}.trw").toList, P)

/-- Prints the faults that a test accepted, and returns their count. -/
def report (seen : List (String × Bool)) : IO Nat := do
  for f in seen do if f.2 then IO.println s!"fault accepted: {f.1}"
  IO.println s!"faults planted {seen.length}, accepted {(seen.filter (·.2)).length}"
  return (seen.filter (·.2)).length

/-- The list with one more entry, in a row of the matrix j that the recording does not name. -/
def extra (L : Terms) (ly : Lay) (P : Cert) (s : Sh Q) (j : Nat) : Terms :=
  let m := (marks (4 * 2 ^ (ly.mi + 5)) (filled P s)).1
  let x := ((List.range (2 ^ (ly.mi + 5))).find? fun x => !m.getD (4 * x + j) true).getD 0
  let one := addrOf ly P (stmt 0)
  { L with tpls := L.tpls.push (5, [(j * 4096 + 64 * (x % 32) + one % 64, 0)])
           terms := L.terms ++ [⟨0, L.tpls.size, x / 32, 0, one / 64, 0, 1, 0⟩] }

/-- The further test that a list holds the recording and nothing else, with its faults. It returns the count of failures. -/
def exactly (list : List UInt8) (pick : Terms → Terms) (ly : Lay) (P : Cert) (s : Sh Q) (plant : Bool) : IO Nat := do
  let some L := (Tie.read list).map pick | return 1
  let ok := exact valQ L ly P s
  IO.println s!"  nothing else: {ok}"
  if !plant then return if ok then 0 else 1
  return (if ok then 0 else 1) + (← report [("the row 1 = 0", exact valQ (extra L ly P s 3) ly P s),
    ("an entry in an unnamed row", exact valQ (extra L ly P s 2) ly P s),
    ("two words at one address", exact valQ L ly { P with wire := P.wire.set! 1 (P.wire.getD 0 0) } s),
    ("a word on a lane of a call", exact valQ L ly { P with wire := P.wire.set! 0 (64 * P.unit.getD (s.ran.headD 0) 0) } s),
    ("a word on the statement", exact valQ L ly { P with wire := P.wire.set! 0 (addrOf ly P (stmt 1)) } s),
    ("two calls at one place", exact valQ L ly { P with unit := P.unit.set! (s.ran.getD 1 0) (P.unit.getD (s.ran.headD 0) 0) } s),
    ("two AND slots at one place", s.nand > 1 && exact valQ L ly { P with and := P.and.set! 1 (P.and.getD 0 0) } s),
    ("a row named twice", exact valQ L ly P { s with lin := s.lin.take 1 ++ s.lin }),
    ("a row left out", exact valQ L ly P { s with lin := s.lin.tail }),
    ("an undeclared word", exact valQ L ly P { s with words := s.words - 1 })])

def twoLayers (dir : String) (F : Tests) : IO Nat := do
  let mut wrong := 0
  let wanted := F.wanted ()
  for (b, b') in F.pairs do
    let (list, P) ← load dir s!"{b}" s!"{b}"
    for x in [b, b'] do
      let rows := F.tie x list P (F.recording x)
      let tables := wanted.any fun w => F.tables w.2 w.1 x list
      IO.println s!"system {x}: rows {rows}, tables {tables}, short inputs {F.small x}"
      (← IO.getStdout).flush
      if !(rows && tables && F.small x) then wrong := wrong + 1
    let some ly := F.lays.lookup b | return 1
    wrong := wrong + (← exactly list id ly P (F.recording b) (some (b, b') = F.pairs.head?))
    if some (b, b') = F.pairs.head? then
      let s := F.recording b
      let other := (F.pairs.getLastD (0, 0)).1
      let some L := Tie.read list | return 1
      wrong := wrong + (← report ((faults P s).map (fun f => (f.1, F.tie b list f.2.1 f.2.2)) ++
        [("a byte more", F.tie b (list ++ [0]) P s), ("another system", F.tie other list P (F.recording other)),
         ("no system", F.small 1)] ++
        [8, 9, 10, 11, 12, 13].flatMap fun ty => (spoiled L ty).map fun L' =>
          (s!"table {ty}", wanted.any fun w => Stack.codeOk L' w.2 ty && Stack.codeOk L w.2 ty)))
  return wrong

open Tree.Rec in
def trees (dir : String) : IO Nat := do
  let mut wrong := 0
  let wanted := ringWanted ()
  for c in sizes do
    let (list, J) ← load dir s!"middle{c.lc}" s!"join{c.lc}"
    let (_, W) ← load dir s!"middle{c.lc}" s!"wrap{c.lc}"
    let (j, w) := ((wholeJoin ops c {}).2, (wholeWrap ops Q.limb c {}).2)
    let tables := wanted.any fun t => t.1 = c.ln && (Tie.read list).any (Stack.listOk t.2 c.lay c.ln 19)
    let ok := [tie c.lay 0 list J j, tie c.lay 1 list W w, small c, tables]
    IO.println s!"middle system {c.lc}: join, wrap, short inputs, tables {ok}"
    if !ok.all id then wrong := wrong + 1
    wrong := wrong + (← exactly list (pick · 0) c.lay J j (c.lc = 8)) + (← exactly list (pick · 1) c.lay W w false)
    if c.lc = 8 then
      wrong := wrong + (← report ((faults J j).map (fun f => (f.1, tie c.lay 0 list f.2.1 f.2.2)) ++
        (faults W w).map (fun f => (f.1, tie c.lay 1 list f.2.1 f.2.2)) ++ [("the other table", tie c.lay 1 list J j)]))
  for o in outers do
    let (list, P) ← load dir s!"{o.1}" s!"{o.1}"
    let ok := tie o.2.2.2 0 list P (wholeOuter ops o.2.1 o.2.2.1 {}).2
    IO.println s!"system {o.1}: rows {ok}"
    if !ok then wrong := wrong + 1
    wrong := wrong + (← exactly list (pick · 0) o.2.2.2 P (wholeOuter ops o.2.1 o.2.2.1 {}).2 false)
  return wrong

def main (a : List String) : IO UInt32 := do
  let dir := a.headD "."
  let mut wrong ← trees dir
  for F in forms do wrong := wrong + (← twoLayers dir F)
  let all := forms.flatMap (·.pairs.flatMap fun p => [p.1, p.2]) =
    Mod.Fidelity.End.bytes ++ High.bytes ++ RingForm.Rec.bytes ++ Pinned.Any.bytes
  IO.println (if wrong = 0 && all then "pass" else "fail")
  return if wrong = 0 && all then 0 else 1
