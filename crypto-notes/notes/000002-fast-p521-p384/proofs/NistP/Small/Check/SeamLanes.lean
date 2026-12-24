import NistP.Small.Check.Seam
/-! # table and pick as functions with lanes, for whole calls in which each run is one statement (not trusted: Small/Seam/Lanes.lean) -/
namespace NistP.Small.Seam
open Isa Isa.Sym NistP.Word NistP.Small.Inv
variable (D : Dump)

/-- The place among the results of ONCE_COMB of the element for table, entry and half. -/
def rank (q : Nat × Nat × Nat) : Nat := 2 * (if D.method = 0 then SmallBase.sixPlaces.idxOf q.2.1 else D.windowPlaces.idxOf (q.1, q.2.1)) + q.2.2
/-- With the tables of a method in the place of those of a point seen once -/
def _root_.NistP.Small.Dump.windowed (D : Dump) : Dump := { D with combs := D.combs.set 2 (D.comb 4) }
def elements : Nat := (places D 2).length

/-- The tables of a point seen once, from the elements that ONCE_COMB leaves (a choice; aidsOk checks it). -/
def laid (split : Bool) : Fn := Id.run do
  let L := D.form.limbs
  let n := L * elements D
  let mut body : Array Stmt := ((List.range (elements D)).map fun r => .app 0 (nodes (L * r) L) L).toArray
  let mut outs := Array.replicate (words D 2) (Atom.c 0)
  for q in places D 2 do
    let c := cells D split 2 q
    for j in List.range L do
      let w := n + L * rank D q + j
      if !split then outs := outs.setIfInBounds (c.getD j 0) (.n w)
      else if q.2.1 % 2 = 0 then
        let v := n + L * rank D (q.1, q.2.1 + 1, q.2.2) + j
        for k in [0, 1] do
          outs := outs.setIfInBounds (c.getD (L * k + j) 0) (.n (2 * n + body.size - elements D))
          body := body.push (.cat [⟨.n w, 32 * k, 32⟩, ⟨.n v, 32 * k, 32⟩])
  return ⟨n, body.toList, outs.toList⟩

def calling (a : Nat) : Stmt → Stmt
  | .app _ l k => .app a l k
  | s => s
def layFn (split : Bool) (canon : Nat) : Fn := ⟨D.form.limbs * elements D, (laid D split).body.map (calling canon), (laid D split).outs⟩

/-- The entries of a public table that pick reads -/
def read (m : Nat) : Nat := if m = (D.comb 0).shape.count then 1 else size D 0 m
def logs : List Nat := ((List.range ((D.comb 0).shape.count + 1)).map fun m => (read D m).log2).eraseDups
/-- What run i takes from pick: half, digit, key, table and the place among its arguments. -/
def taken (i : Nat) : List (Nat × Nat × Nat × Nat × Nat) :=
  let (s, L) := ((D.comb 0).shape, D.form.limbs)
  let n := if i = 5 then 2 * D.points else D.points
  let first := (D.run i).memIn.length - 2 * n * L
  if ![5, 7, 14, 25].contains i then [] else [0, 1].flatMap fun h =>
    (List.range n).map (fun j => (h, j, j / s.columns / s.count, j / s.columns % s.count, first + (h * n + j) * L)) ++ if i = 14 || i = 25 || i = 5 && D.top then [] else [(h, n, 0, s.count, first - (2 - h) * L)]

/-- From a on: canon, flip, neg; lay; then for each size of public tables the 15 references. -/
def aids (split : Bool) (parts : List Fn) (a : Nat) : List Fn :=
  parts ++ layFn D split a :: (logs D).zipIdx.flatMap fun g =>
    let b := a + 4 + 15 * g.2
    (refs D.form.limbs b g.1).take 11 ++ (List.range 4).map fun q => signedFn D.form.limbs g.1 (16 * q) (b + 7 + q) (a + 1)

def halfAt (L g h : Nat) : List Nat := (List.range (2 ^ g)).flatMap fun e => List.range' (2 * L * e + h * L) L
def layLanes : List Lane := (List.range (D.comb 2).shape.count).flatMap fun m => [0, 1].map fun h =>
  ⟨"table", (List.range (size D 2 m)).map fun e => .elem D.form.entryClass (List.range' (D.form.limbs * rank D (m, e, h)) D.form.limbs),
    [.data (size D 2 m) (D.form.half ((D.comb 2).at'.getD m 0) (size D 2 m) h) 0], []⟩
def scanLane (L g h lo : Nat) : Lane :=
  ⟨if h = 0 then "scan.x" else "scan.n", [.data (1000 + 2 ^ g) (halfAt L g h), .bits (2 * L * 2 ^ g) lo 15], [.elem h (List.range L) (.cast 0)], []⟩
/-- Numbers of functions, widths and lanes -/
def lanes (a : Nat) : List (Nat × Nat × List Lane) :=
  (a + 3, words D 2, layLanes D) :: (logs D).zipIdx.flatMap fun g => [0, 1].flatMap fun h => (List.range 4).map fun q =>
    (a + 4 + 15 * g.2 + 3 + 8 * h + q, D.form.limbs, [scanLane D.form.limbs g.1 h (16 * q)])

def plain (f : Fn) : Bool := f.body.all fun | .app .. => false | _ => true

def aidsOk (split : Bool) (parts : List Fn) : Bool :=
  let L := D.form.limbs
  let T : Table := (parts ++ layFn D split 0 :: refs L 4 0).map some
  let l := (places D 2).map (view D split 4 2 0)
  let U := T ++ [some (wrapFn (words D 2) l)]
  parts.length == 3 && parts.all plain && flipOk (parts.map some) L && (logs D).all (· ≤ 9) && (layFn D split 0).outs.length == words D 2 && wfTable 0 U &&
    (layLanes D).all (fun x => x.outs.all fun | .data k p _ => 0 < k && k < 1000 && p.all (· < words D 2) | _ => false) &&
    l.all (·.args.all (· < words D 2)) && (places D 2).all (rank D · < elements D) &&
    Text.tie (pickTable (fun _ => true) U 0) (compFn (L * elements D) 3 (words D 2) T.length (l.map (·.width)).sum)
      (wrapFn (L * elements D) ((places D 2).map fun q => ⟨0, List.range' (L * rank D q) L, L⟩)) []

/-- Before the runs that take points from pick or the tables of a point seen once, these become calls of the functions from a on (a search).
run gives the number of the run that a function stands for, pub the input at which the public tables of G (0) and of the key (1) begin. -/
def polish (a : Nat) (run : Nat → Option Nat) (pub : Nat → Nat) (g : Fn) : Fn := Id.run do
  let L := D.form.limbs
  let mut place : Array Nat := Array.range g.nIn
  let mut (next, out) := (g.nIn, #[])
  let mut (comb, digits) := (0, 0)
  let mut tables : Option Nat := none
  for s in g.body do
    let move : Atom → Atom := fun | .n i => .n place[i]! | x => x
    let mut t : Stmt := match s with
      | .op o x y z => .op o (move x) (move y) (move z)
      | .cat l => .cat (l.map fun x => { x with src := move x.src })
      | .sel x l => .sel (move x) (l.map move)
      | .app f l k => .app f (l.map move) k
      | .assert x => .assert (move x)
    if let .app f l k := t then
      if let some i := run f then
        let r := D.run i
        if (i == 1 && !D.has 3 || i == 6 || i == 14) then
          if tables.isNone then
            out := out.push (.app (a + 3) (nodes (comb + 1) (L * elements D)) (words D 2)); tables := some next; next := next + words D 2
          t := .app f (l.take r.tableAt ++ nodes tables.get! (words D 2) ++ l.drop r.in0At) k
        if let .app _ l _ := t then
          let mut args := l.toArray
          for (h, j, key, m, p) in taken D i do
            let z := read D m
            out := out.push (.app (a + 4 + 15 * (logs D).idxOf z.log2 + 3 + 8 * h + j % 4) (nodes (pub key + (D.comb 0).at'.getD m 0) (2 * L * z) ++ [.n (digits + 1 + j / 4)]) L)
            for c in List.range L do args := args.setIfInBounds (p + c) (.n (next + c))
            next := next + L
          t := .app f args.toList k
        if i == 10 || i == 17 then comb := next; tables := none
        if i == 4 || i == 11 || i == 13 then digits := next
    out := out.push t
    place := place ++ Array.range' next s.width
    next := next + s.width
  let h : Fn := ⟨g.nIn, out.toList, g.outs.map fun | .n i => .n place[i]! | x => x⟩
  return h

/-- The halves of the public tables among the inputs. -/
def publicGiven (pub : Nat → Nat) (keys : Nat) : List Given := (List.range keys).flatMap fun key => (List.range (2 * (D.comb 0).shape.count + 2)).map fun j =>
  .data (1000 + read D (j / 2)) ((halfAt D.form.limbs (read D (j / 2)).log2 (j % 2)).map (pub key + (D.comb 0).at'.getD (j / 2) 0 + ·)) (300 + 100 * key + j)

end NistP.Small.Seam
