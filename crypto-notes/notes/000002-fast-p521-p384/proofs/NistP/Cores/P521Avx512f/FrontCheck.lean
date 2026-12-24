import NistP.Cores.P521Avx512f.FrontTable
import NistP.Spec.Params
import Isa.Word.Text
import NistP.Cores.Glue.Search
import NistP.Scalar.Schedule
/-!
# The parts of the routines that depend on bits of the scalar: definitions and checks
-/
namespace NistP.Cores.P521Avx512f
open Isa Isa.Sym NistP.Arith NistP.Word Isa.Word

/-- The bits of `K` at the bit positions `ps`, the first lowest. -/
def bitsAt (K : Nat) : List Nat → Nat
  | [] => 0
  | p :: r => (K.testBit p).toNat + 2 * bitsAt K r

def placeBits (ps : List Nat) : List Bits := ps.map fun j => ⟨j / 64, j % 64, 1⟩

/-- Nine words of 64 bits. -/
def scalar : Fe := (List.range 9).map fun i => (0 + i, 2 ^ (64 * i))

/-- For each value `v` of the bits `ps` of the input, the results `outs` are given by a function that passes `chk v`. -/
def casesOk (g : Fn) (outs ps : List Nat) (chk : Nat → Fn → Bool) : Bool :=
  outs.all (· < g.outs.length) &&
  match flatten .nil 0 (g.pick outs) with
  | none => false
  | some h => allBelow (fun v =>
      match normAt true .nil 0 h h.nIn (fixBits (placeBits ps) v (idArgs h.nIn)) with
      | some r => chk v r
      | none => false) (2 ^ bitsLen (placeBits ps))

/-! ## Limbs in double-precision floating point -/

def pos (i : Nat) : Nat := (521 * i + 10) / 11
/-- Half the range of limb `i`. -/
def half (i : Nat) : Int := 2 ^ (pos (i + 1) - pos i - 1)
/-- Word `i` as a multiple of 2^-48. -/
def dbl (i : Nat) : Nat := 1027 * vbase + i

/-- `n` words from `a` on, with their ranges. -/
def dWords (a n : Nat) (r : Nat → Rng) : Ranges := (List.range n).map fun i => (dbl (a + i), r i)
/-- `m` elements of eleven limbs from word `a` on. -/
def dElems (a m : Nat) : List Fe := (List.range m).map fun e => (List.range 11).map fun i => (dbl (a + (11 * e + i)), 2 ^ pos i)

def limb (r : Rng) (w : W) : Int := dec r.lo (f2i 1026 w)
def limbSum (g : Nat → Int) : List Nat → Int
  | [] => 0
  | i :: l => 2 ^ pos i * g i + limbSum g l

/-! ## The comb -/

/-- First tooth and number of teeth. -/
def sets : List (Nat × Nat) := (List.range 12).map (fun s => (5 * s, 5)) ++ [(60, 6)]
def offset : Nat := (2 ^ 528 - 1 - params521.n) / 2

/-- An x-coordinate comes with 2^52 in each limb; a y-coordinate is centred. -/
def entryRng (j : Nat) : Rng :=
  if j % 22 < 11 then ⟨2 ^ 52, 2 ^ 52 + 2 * half (j % 22) - 1⟩ else ⟨-half (j % 22 - 11), half (j % 22 - 11)⟩
def bias : Int := limbSum (fun i => 2 ^ 52 + half i) (List.range 11)

/-- After the entries come the y-coordinates as they are read from the table, in the form of the x-coordinates. -/
def lookRng (n : Nat) : Rng := if n < 2288 then entryRng n else entryRng ((n - 2288) % 11)

/-- For lane `l` and set `s`: `bias - x` and `-y` of the signed point. -/
def lookOut : Side := { words := dWords 0 3432 lookRng, sums := [], elems := dElems 0 208 }

def places (s : Nat × Nat) (l : Nat) : List Nat := (List.range 8).map fun i => 8 * (s.1 + i) + l
def rowOf (t v : Nat) : Nat := Sched.index v (v.testBit (t - 1)) ((List.range (t - 1)).map .bit)

def consts : List Atom → Option (List W)
  | [] => some []
  | .c v :: r => (consts r).map (v :: ·)
  | _ => none

def entryOk (t : Nat) (rows : List (Int × Int)) (v : Nat) (r : Fn) : Bool :=
  match consts r.outs, rows[rowOf t v]? with
  | some ws, some e =>
    (List.range 22).all (fun j => limb (entryRng j) (ws.getD j 0) ≤ (entryRng j).hi) &&
    (limbSum (fun i => limb (entryRng i) (ws.getD i 0)) (List.range 11) - (bias - e.1)) % params521.p == 0 &&
    (limbSum (fun i => limb (entryRng (11 + i)) (ws.getD (11 + i) 0)) (List.range 11) -
      (if v.testBit (t - 1) then -e.2 else e.2)) % params521.p == 0
  | _, _ => false

def rawOk (r : Fn) : Bool :=
  match consts r.outs with
  | some ws => (List.range 11).all fun j => limb (entryRng j) (ws.getD j 0) ≤ (entryRng j).hi
  | none => false

def looksOk (g : Fn) : Bool :=
  (List.range 8).all fun l => (List.range 13).all fun s =>
    let q := sets.getD s default
    casesOk g (List.range' (22 * (13 * l + s)) 22) (places q l) (entryOk q.2 (stored.getD s [])) &&
    casesOk g (List.range' (2288 + 11 * (13 * l + s)) 11) (places q l) fun _ => rawOk

def wordOf (k i : Nat) : W := BitVec.ofNat 64 (k >>> (64 * i))

fn_table scalarFns from "front.fn"

/-- `k + offset`. -/
abbrev addFn : Fn := scalarFns.add

/-- `h` is `g` after `addFn`. -/
def baseOk (h a g : Fn) (o1 o2 : Occ) : Bool :=
  wfBody h.nIn h.body && h.nIn == 9 && sameFn .nil 0 a addFn && looksOk g && g.outs.length == 3432 &&
  match sitesOf h [a, g] [o1, o2] with
  | some [(0, i1, x1), (1, i2, x2)] => i1 == (List.range 9).map .n && i2 == x1 && x2 == h.outs
  | _ => false

/-! ## The variable point -/

/-- `K`, the mask of "K is even", and ±4 as a multiple of 2^-44; by bit 520 of `k`. -/
def recodeOk (h : Fn) : Bool :=
  h.nIn == 9 && allBelow (fun v => sameAt true .nil 0 h (if v = 0 then scalarFns.keep else scalarFns.turn) [] [] 9
    (fixBits (placeBits [520]) v (idArgs 9))) (2 ^ bitsLen (placeBits [520]))

def fourAt : Nat := 1031 * vbase + 10

def recodeOut : Side where
  words := [(9, ⟨-1, 0⟩), (fourAt, ⟨-4, 4⟩)]
  sums := [(scalar, ⟨0, 2 ^ 520 - 1⟩)]
  elems := [scalar, [(9, -1)], [(fourAt, 1)]]

/-- Limbs of at most `half + e` in size. -/
def unitRng (e : Int) (j : Nat) : Rng := ⟨-(half (j % 11) + e), half (j % 11) + e⟩

/-- `K`; then for lane `j` and entry `r` the two coordinates. -/
def selectIn (e : Int) : Side where
  words := dWords 9 1408 (unitRng e)
  sums := [(scalar, ⟨0, 2 ^ 520 - 1⟩)]
  elems := scalar :: dElems 9 128

def selectOut (e : Int) : Side := { words := dWords 0 2860 (unitRng e), sums := [], elems := dElems 0 260 }

def lane (i : Nat) : Nat := min (i / 16) 7
def digitPlaces (i : Nat) : List Nat := List.range' (4 * i + 1) (if i = 129 then 3 else 4)
def digitPlus (i v : Nat) : Bool := i == 129 || v.testBit 3
def digitRow (i v : Nat) : Nat := Sched.index v (digitPlus i v) [.bit 0, .bit 1, .bit 2]

/-- The 22 words from `a` on, the signs of the last eleven turned unless `plus`. -/
def takeFn (a : Nat) (plus : Bool) : Fn where
  nIn := 1417
  body := (List.range 11).map fun i => .op (.tern 120) (.n (a + 11 + i)) (.c (-1)) (.c 0x8000000000000000)
  outs := (List.range 11).map (fun i => .n (a + i)) ++ (List.range 11).map fun i => .n (if plus then a + 11 + i else 1417 + i)

def selectOk (g : Fn) : Bool :=
  g.outs.length == 2860 && (List.range 130).all fun i =>
    casesOk g (List.range' (22 * i) 22) (digitPlaces i) fun v r =>
      r.nIn == 1417 && sameAt true .nil 0 r (takeFn (9 + 22 * (8 * lane i + digitRow i v)) (digitPlus i v)) [] [] 1417 (idArgs 1417)

/-! ## The same sides without assumptions on the scalar -/

/-- Any nine words. -/
def anyScalar : Side := { words := [], sums := [], elems := [scalar] }
def recodeAny : Side := { recodeOut with sums := [] }
def selectAny (e : Int) : Side := { selectIn e with sums := [] }

/-! ## Finding the parts in a core (not trusted) -/

def numbered (g : Fn) : Array (Nat × Stmt) :=
  (g.body.foldl (fun (a : Nat × Array (Nat × Stmt)) s => (a.1 + s.width, a.2.push (a.1, s))) (g.nIn, #[])).2

def entryWords (s l x : Nat) : List W :=
  let q := sets.getD s default
  let v := bitsAt x (places q l)
  let e := (stored.getD s []).getD (rowOf q.2 v) default
  let off := limbSum half (List.range 11)
  let field (y : Int) (i : Nat) : Int := ((y + off) % params521.p) / 2 ^ pos i % (2 * half i)
  (List.range 11).map (fun i => BitVec.ofInt 64 (0x4030000000000000 + field (-e.1) i)) ++
  (List.range 11).map (fun i => F64.round false ((if v.testBit (q.2 - 1) then -1 else 1) * (field e.2 i - half i) * 2 ^ 1026) 0) ++
  (List.range 11).map fun i => BitVec.ofInt 64 (0x4030000000000000 + field e.2 i)

/-- The part of the comb from the scalar to the entries, and the data for `baseOk`. -/
def baseCut (g : Fn) : (Fn × Occ) × Fn × Fn × Occ × Occ := Id.run do
  let ks := (List.range 6).map fun i => (7 ^ (200 + 31 * i)) % params521.n
  let σs := ks.map fun k => g.body.foldl (Stmt.exec fun _ _ => []) ((List.range 9).map (wordOf k)).toArray
  let mut m : Std.HashMap (List W) Nat := {}
  for (n, s) in numbered g do
    if s.width = 1 && !(s matches .op (.fma ..) ..) then m := m.insertIfNew (σs.map (·.getD n 0)) n
  let mut outs := #[]
  let mut raw := #[]
  for l in List.range 8 do
    for s in List.range 13 do
      let ws := ks.map fun k => entryWords s l (k + offset)
      for j in List.range 22 do outs := outs.push (m.getD (ws.map (·.getD j 0)) 0)
      for j in List.range' 22 11 do raw := raw.push (m.getD (ws.map (·.getD j 0)) 0)
  outs := outs ++ raw
  let xs := (List.range 9).map fun i => m.getD (ks.map fun k => wordOf (k + offset) i) 0
  let (h, o) := Glue.cutOut g (List.range 9) outs.toList
  let ρ := fun n => 9 + o.pos.idxOf n
  let idx : Std.HashMap Nat Nat := .ofList (o.pos.zipIdx.map fun (n, i) => (n, 9 + i))
  let (a, o1) := Glue.cutOut h (List.range 9) (xs.map ρ)
  let (b, o2) := Glue.cutOut h (xs.map ρ) (outs.toList.map (idx.getD · 0))
  pure ((h, o), a, b, o1, { o2 with id := 1 })

/-- The recoding and the selection. -/
def mulCut (g : Fn) : (Fn × Occ) × (Fn × Occ) := Id.run do
  let b := numbered g
  let gm : Std.HashMap Nat Stmt := .ofList b.toList
  let first (p : Stmt → Bool) : Nat := ((b.find? (p ·.2)).map (·.1)).getD 0
  let ks := (List.range 9).map fun i => first fun s => match s with | .op .mux _ _ (.n j) => j == i | _ => false
  let even := first fun s => match s with
    | .op .sub (.n j) (.c 1) _ => gm[j]? == some (.cat [⟨.n ks[0]!, 0, 1⟩])
    | _ => false
  let four := first fun s => match s with | .cat [⟨.c v, 0, 63⟩, _] => v == 0x3d50000000000000 | _ => false
  let digit (x : Atom) : Option Nat := do
    let .n i := x | none
    let .cat [⟨.n w, 0, 3⟩] ← gm[i]? | none
    let .op (.tern 195) (.n a) _ _ ← gm[w]? | none
    let .cat (⟨.n k, lo, _⟩ :: _) ← gm[a]? | none
    pure ((64 * ks.idxOf k + lo - 1) / 4)
  let mut signed : Std.HashMap Nat Nat := {}
  for (n, s) in b do if let .op (.tern 120) (.n a) _ _ := s then signed := signed.insert a n
  let mut xs : Array (Array (Nat × List Atom)) := .replicate 130 #[]
  let mut ys := xs
  for (n, s) in b do
    if let .sel x alts := s then
      if let some i := digit x then
        match signed[n]? with
        | some t => ys := ys.modify i (·.push (t, alts))
        | none => xs := xs.modify i (·.push (n, alts))
  let node (a : Atom) : Nat := match a with | .n i => i | _ => 0
  let tab := (List.range 8).flatMap fun j => (List.range 8).flatMap fun r =>
    (xs[16 * j]! ++ ys[16 * j]!).toList.map fun e => node (e.2.getD r (.c 0))
  let outs := (List.range 130).flatMap fun i => (xs[i]! ++ ys[i]!).toList.map (·.1)
  pure (Glue.cutOut g (List.range 9) (ks ++ [even, four]), Glue.cutOut g (ks ++ tab) outs)

end NistP.Cores.P521Avx512f
