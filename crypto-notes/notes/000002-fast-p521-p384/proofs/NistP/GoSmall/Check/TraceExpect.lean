import NistP.GoSmall.Check.TraceSym
import NistP.GoSmall.Check.TraceFields
import NistP.Spec.Params
/-! # What the entries are expected to do (not trusted: `Trace/End.lean`) -/
namespace NistP.GoSmall.Trace

structure Consts where
  p : Nat
  n : Nat
  size : Nat
  shape : Shape
  offset : Nat
  started : Nat
  half : Nat := 0
  rr : Nat := 0
  first : Nat := 100                 -- the number of the first table
  head : Nat := 300                  -- and of the head
  headLen : Nat := 0
  lengths : List (Nat × Nat) := []   -- tables with their lengths
  lens : List Nat          -- of the tables, in words
  entry : Nat := 0                   -- words
  style : Nat := 0                   -- how the lookups are written
  gx : Nat := 0
  gy : Nat := 0
  b : Nat := 0

def Consts.len (K : Consts) (m : Nat) : Nat := K.lens.getD m 0

/-- What one form of the package has for one use. -/
structure Use where
  shape : Shape
  first : Nat              -- the inputs that hold the tables of G
  head : Nat               -- and its head
  headLen : Nat
  entry : Nat
  lens : List Nat          -- of the tables, in words
  keep : List Src          -- zero in the workspace of a sum, between calls
  wiped : List Src         -- all of it
  both : List Src          -- zero in all workspaces of a whole call
  clean : List Src         -- the same, with all of the last
  style : Nat := 0
  room : Nat := 0          -- the cells before the last
  size : Nat := 0          -- the cells of the workspace of a sum

def Use.len (U : Use) (m : Nat) : Nat := U.lens.getD m 0

/-- With the tables from the numbers `a` on, of which the first has its head at `b`. -/
def Use.consts (U : Use) (c : Params) (R : Nat) (a : List Nat) (b : Nat) (heads := if a = [] then [] else [b]) : Consts :=
  let o := (2 ^ (U.shape.columns * U.shape.teeth) - c.n) / 2
  ⟨c.p, c.n, c.bytes, U.shape, o, o - 2 ^ U.shape.columns, R / 2 % c.n, R * R % c.n, a.headD U.first, b, U.headLen,
    a.flatMap (fun x => (List.range U.shape.count).map fun m => (x + m, U.len m)) ++ heads.map (·, U.headLen), U.lens, U.entry, U.style, c.gx, c.gy, c.b⟩

def Use.tables (U : Use) (a : Nat) : List Nat := (List.range U.shape.count).map (a + ·)

def free (f : String) : Bool := ["==", "!=", "&", "|", "+", "words.add", "words.sub", "words.isZero", "modulus.inRange", ">>", "<<", "uint64", "-uint64", "uint8", "shape.digits", "hashReset", "words.halve", "limbs.setWords"].contains f

def RTree.needing {δ : Type} (n : List (String × List δ)) : RTree δ → RTree δ
  | .ret m v => .ret (n ++ m) v
  | .fork m c a b => .fork (n ++ m) c a b
  | .more => .more
/-- What is returned goes on. -/
def RTree.bind {δ : Type} : RTree δ → (List δ → RTree δ) → RTree δ
  | .ret n v, k => (k v).needing n
  | .fork n c a b, k => .fork n c (a.bind k) (b.bind k)
  | .more, _ => .more

namespace Sig
variable {α δ : Type} (S : Sig α δ) (K : Consts)

def f (name : String) (l : List δ) : δ := S.call name 0 l
def set (d : δ) : α := S.cast (S.f "set" [d])
def digit (z : Nat) (u : δ) (m j : Nat) : δ :=
  S.call "shape.digits" j [S.num K.shape.columns, S.num K.shape.teeth, S.num K.shape.count, S.num K.shape.columns, u, S.num m, S.num z]

/-- Table and digit of each point of a sum; a side is the number of its comb's first table and the scalar. -/
def picks (z sides : Nat) (a b : Nat × δ) : List (List δ) :=
  (List.range (sides * K.shape.count * K.shape.columns)).map fun k =>
    let i := k / K.shape.columns
    let side := if i < K.shape.count then a else b
    [S.inp (side.1 + i % K.shape.count), S.digit K z side.2 (i % K.shape.count) (k % K.shape.columns)]

/-- The lookups for a table and a digit; a third one gives the sign. -/
def looks (m : String) (x : List δ) : List (String × List δ) :=
  let sign := ("sign", [S.f "-uint64" [S.f "&" (x.drop 1 ++ [S.num 1])]])
  let bare := S.f "&" (x.drop 1 ++ [S.num 32767])
  let i := S.f ">>" [bare, S.num 1]
  match K.style with
  | 0 => [(m ++ ".x", x), (m ++ ".n", x)]
  | 1 => [("at.x", x.take 1 ++ [S.f "uint64" [i]]), ("at.y", x.take 1 ++ [S.f "uint64" [i]]), sign]
  | _ => [("three.x", x.take 2), ("three.y", x.take 2), ("sign", [S.f "-uint64" [x.getD 2 (S.f "&" (x.drop 1 ++ [S.num 1]))]])]

/-- In style 2 the low bits are taken from a word with four digits. -/
def odd (l : List (List δ)) (i : Nat) : δ :=
  let d (j : Nat) := S.f "uint64" [(l.getD (i - i % 4 + j) []).getD 1 (S.num 0)]
  let up (j : Nat) := S.f "<<" [d j, S.num (16 * j)]
  S.f "&" [S.f ">>" [S.f "|" [S.f "|" [S.f "|" [d 0, up 1], up 2], up 3], S.num (16 * (i % 4))], S.num 1]
def signed (l : List (List δ)) : List (List δ) := if K.style = 2 then l.zipIdx.map fun x => x.1 ++ [S.odd l x.2] else l

def points (m : String) (l : List (List δ)) : List (α × α) := l.map fun x =>
  let v := (S.looks K m x).map fun y => S.cast (S.f y.1 y.2)
  (v.headD S.zero, (v.drop 1).foldl S.mul S.one)
def found (m : String) (l : List (List δ)) : List (String × List δ) := l.flatMap (S.looks K m)
def lengths : List (String × List δ) := K.lengths.map fun x => ("length", [S.inp x.1, S.num x.2])
def touches (l : List (List δ)) : List (String × List δ) :=
  (List.range (l.length / K.shape.columns)).map fun i =>
    let r := (l.drop (i * K.shape.columns)).take K.shape.columns
    ("touch", (r.headD []).take 1 ++ S.num K.shape.columns :: r.flatMap (·.drop 1) ++ [S.num K.entry])

def compare (zz : α) (x : δ) : Nat → δ → RTree δ
  | 0, _ => .more
  | k + 1, r =>
    .fork [] (S.f "==" [S.f "modulus.inRange" [S.num K.p, r], S.num 1])
      (.fork [("set", [r])] (S.f "==" [S.get (S.mul (S.set r) zz), x]) (.ret [] [S.num 1]) (compare zz x k (S.f "words.add" [r, S.num K.n])))
      (.ret [] [S.num 0])

abbrev Needs (δ : Type) := List (String × List δ)
abbrev Head := SmallBase.Ops.Head

def head : Head α × Needs δ :=
  let x (m : String) (d : Nat) := (m, [S.inp K.head, S.num d])
  let v (m : String) (d : Nat) := S.cast (S.f m (x m d).2)
  (((v "pick.x" 0, v "pick.n" 0), v "pick.x" 2, v "pick.n" 2), [("set", [S.num 1]), x "pick.x" 0, x "pick.n" 0, x "pick.x" 2, x "pick.n" 2, ("length", [S.inp K.head, S.num K.headLen])])

def table (secret len : Nat) (t : List (α × α)) : δ × Needs δ :=
  let x := S.f "table" (S.num secret :: S.num len :: t.flatMap fun q => [S.get q.1, S.get q.2])
  (x, [("length", [x, S.num len])])
/-- `point` on the two halves of an encoding, and on an encoding. -/
def onCurve (a b : List δ) (no : RTree δ) (yes : δ → δ → RTree δ) : RTree δ :=
  let (x, y) := (S.f "words.setBytes" a, S.f "words.setBytes" b)
  let below (v : δ) := S.call "words.sub" 1 [v, S.num K.p]
  .fork [("words.setBytes", a), ("words.setBytes", b)] (S.f "==" [S.f "&" [below x, below y], S.num 0]) no <|
  .fork ([S.num 1, x, y, S.num 3, S.num K.b].map fun v => ("set", [v]))
    (S.f "==" [S.f "words.isZero" [S.f "words.sub" [S.get (S.mul (S.sub (S.mul (S.set x) (S.set x)) (S.set (S.num 3))) (S.set x)), S.get (S.sub (S.mul (S.set y) (S.set y)) (S.set (S.num K.b)))]], S.num 1]) (yes x y) no
def decoded (q : δ) (no : RTree δ) (yes : δ → δ → RTree δ) : RTree δ :=
  let lo := [q, S.num 1, S.num (1 + K.size)]
  let hi := [q, S.num (1 + K.size), S.f "len" [q]]
  .fork [("len", [q])] (S.f "!=" [S.f "len" [q], S.num (1 + 2 * K.size)]) no <|
  .fork [("byte", [q, S.num 0])] (S.f "!=" [S.f "byte" [q, S.num 0], S.num 4]) no <|
    (S.onCurve K [S.f "cut" lo] [S.f "cut" hi] no yes).needing [("cut", lo), ("cut", hi)]
def starts (l : List δ) : Needs δ := (S.num 216 :: l).map fun x => ("set", [x])

/-- `seen`: the head and the table. -/
def seenAs (secret : Nat) (x y factor : δ) : (Head α × δ) × Needs δ :=
  let c := S.seen (S.set (S.num 3)) (S.set (S.num 216)) K.shape (S.set x) (S.set y) (S.set factor)
  ((c.1, (S.table secret (K.len 0) c.2).1), S.starts [factor] ++ (S.table secret (K.len 0) c.2).2)

def given (l : List (Nat × δ)) : Sig α δ := { S with inp := fun h => (l.lookup h).getD (S.inp h) }
def plus (a : δ) (b : Nat) : δ := S.f "words.add" [a, S.num b]

/-- The sums of a verification for the half scalars: with the key's tables from 200 on, or for the key (x, y) that is seen once. -/
def twice (u v : δ) : Head α × Needs δ :=
  let l := S.picks K 0 2 (K.first, S.plus u K.started) (200, S.plus v K.offset)
  (S.summed K.shape.columns (S.head K).1 (S.points K "pick" l), (S.head K).2 ++ S.found K "pick" l ++ S.touches K l)
def once (K' : Consts) (x y u v : δ) : Head α × Needs δ :=
  let c := S.seenAs K' 0 x y (S.num 1)
  let l := S.picks K 0 1 (K.first, S.plus u K.offset) (K.first, S.plus u K.offset)
  let l' := (S.given [(200, c.1.2)]).picks K' 0 1 (200, S.plus v K'.started) (200, S.plus v K'.started)
  (S.bothSum K.shape.columns (S.points K "pick" l) c.1.1.1 c.1.1.2 (S.points K' "pick" l'),
    c.2 ++ S.found K "pick" l ++ S.touches K l ++ S.found K' "pick" l' ++ S.touches K' l')

/-- `sum` hands the result on, or ends. -/
def verify (sum : δ → δ → (Head α × Needs δ → RTree δ) → RTree δ) : RTree δ :=
  let n := S.num K.n
  let len := S.f "len" [S.inp 1]
  let lo := [S.inp 1, S.num 0, S.num K.size]
  let hi := [S.inp 1, S.num K.size, len]
  let r := S.f "words.setBytes" [S.f "cut" lo]
  let s := S.f "words.setBytes" [S.f "cut" hi]
  let left := S.f "curve.leftmost" [S.inp 0]
  let e := S.f "modulus.reduce" [n, left]
  let w := S.f "modulus.inverse" [n, s, S.num 1]
  .fork (("len", [S.inp 0]) :: ("len", [S.inp 1]) :: S.lengths K) (S.f "==" [S.f "len" [S.inp 0], S.num 0]) (.ret [] [S.num 0]) <|
  .fork [] (S.f "!=" [len, S.num (2 * K.size)]) (.ret [] [S.num 0]) <|
  .fork [("cut", lo), ("cut", hi), ("words.setBytes", [S.f "cut" lo]), ("words.setBytes", [S.f "cut" hi])]
    (S.f "==" [S.f "&" [S.f "modulus.inRange" [n, r], S.f "modulus.inRange" [n, s]], S.num 0]) (.ret [] [S.num 0]) <|
  RTree.needing [("curve.leftmost", [S.inp 0]), ("modulus.reduce", [n, left]), ("modulus.inverse", [n, s, S.num 1]), ("modulus.mul", [n, e, w]), ("modulus.mul", [n, r, w])] <|
  sum (S.f "modulus.mul" [n, e, w]) (S.f "modulus.mul" [n, r, w]) fun z => .fork z.2
    (S.f "==" [S.f "words.isZero" [S.get z.1.2.1], S.num 1]) (.ret [("PublicKey.standardVerify", [S.inp 6, S.inp 0, S.inp 1])] [S.f "PublicKey.standardVerify" [S.inp 6, S.inp 0, S.inp 1]]) <|
  S.compare K z.1.2.1 (S.get z.1.1.1) 3 r

def verifyKept : RTree δ := S.verify K fun u v k => k (S.twice K u v)
def verifyOnce (K' : Consts) : RTree δ := S.verify K fun u v k => S.decoded K (S.inp 6) (.ret [] [S.num 0]) fun x y => k (S.once K K' x y u v)

/-- `multiple` after the halving of `d`: the x-coordinate, twice the y-coordinate if `full`, and F². -/
def times (h : Head α × Needs δ) (full : Bool) (d : δ) : (δ × δ × δ) × Needs δ :=
  let u := S.plus (S.f "modulus.mul" [S.num K.n, d, S.num K.half]) K.started
  let l := S.signed K (S.picks K 1 1 (K.first, u) (K.first, u))
  let r := S.summed K.shape.columns h.1 (S.points K "scan" l)
  let i := [S.num K.p, S.get (if full then r.2.2 else r.2.1), S.num 0]
  let j := S.set (S.f "modulus.inverse" i)
  let q := if full then S.nth (S.affine ([r.1], r.2) j) 0 else (S.mul r.1.1 j, S.zero)
  ((S.get q.1, S.get q.2, S.get r.2.1), [("modulus.mul", [S.num K.n, d, S.num K.half]), ("modulus.inverse", i), ("set", [S.f "modulus.inverse" i])] ++ h.2 ++
    S.found K "scan" l ++ S.lengths K)

def bytes (v : δ) : List δ := (List.range K.size).map (S.call "words.fillBytes" · [v, S.num K.size])

/-- A number after it was stored in a key and taken out again. -/
def kept (x : δ) : δ := S.f "words.setLimbs" [S.f "limbs.setWords" [x]]
def keeps (x : δ) : String × List δ := ("words.setLimbs", [S.f "limbs.setWords" [x]])

def sign : RTree δ :=
  let n := S.num K.n
  let k := S.f "modulus.mul" [n, S.inp 0, S.num K.half]
  let x := (S.times K (S.head K) false (S.inp 0)).1.1
  let r := S.f "modulus.reduce" [n, x]
  let a := S.f "words.add" [S.f "modulus.mul" [n, r, S.kept (S.inp 2)], S.inp 1]
  let last := [n, S.f "modulus.reduce" [n, a], S.f "modulus.inverse" [n, k, S.num 0]]
  let s := S.f "modulus.mul" last
  .fork (S.lengths K) (S.f "==" [S.f "modulus.inRange" [n, S.inp 0], S.num 0]) (.ret [] [S.num 0, S.num 1]) <|
  .fork ([("modulus.reduce", [n, x]), S.keeps (S.inp 2), ("modulus.mul", [n, r, S.kept (S.inp 2)]), ("modulus.reduce", [n, a]), ("modulus.inverse", [n, k, S.num 0]), ("modulus.mul", last)] ++
      (S.times K (S.head K) false (S.inp 0)).2)
    (S.f "==" [S.f "|" [S.f "words.isZero" [r], S.f "words.isZero" [s]], S.num 1]) (.ret [] [S.num 0, S.num 1]) <|
  .ret [("words.fillBytes", [r, S.num K.size]), ("words.fillBytes", [s, S.num K.size])] (S.num (2 * K.size) :: S.bytes K r ++ S.bytes K s ++ [S.num 0])

def ecdh (h : Head α × Needs δ) (key : List δ) : RTree δ :=
  let t := S.times K h false (S.kept (S.f "words.setBytes" key))
  .fork (("words.setBytes", key) :: S.keeps (S.f "words.setBytes" key) :: ("words.fillBytes", [t.1.1, S.num K.size]) :: t.2) (S.f "==" [S.f "words.isZero" [t.1.2.2], S.num 1]) .more <| .ret []
    (S.num K.size :: S.bytes K t.1.1 ++ [S.num 0])

def point (key : List δ) : RTree δ :=
  let t := S.times K (S.head K) true (S.kept (S.f "words.setBytes" key))
  let h := S.f "words.halve" [t.1.2.1, S.num K.p]
  let four := [S.f "&" [S.f "-uint64" [S.f "words.isZero" [t.1.2.2]], S.num 4], S.num 4]
  .ret (("^", four) :: ("words.setBytes", key) :: S.keeps (S.f "words.setBytes" key) :: ("words.fillBytes", [t.1.1, S.num K.size]) :: ("words.fillBytes", [h, S.num K.size]) :: t.2)
    (S.num (1 + 2 * K.size) :: S.f "uint8" [S.f "^" four] :: S.bytes K t.1.1 ++ S.bytes K h)

def seed : List δ := S.num 33 :: S.num 1 :: (List.range 32).map fun i => S.inp (500 + i)
/-- For a peer that is seen once; `K` has no lengths. -/
def ecdhOnce (no : RTree δ) (key : List δ) : RTree δ :=
  RTree.needing [("words.setBytes", key), ("words.setBytes", S.seed)] <| S.decoded K (S.inp 6) no fun x y =>
    let c := S.seenAs K 1 x y (S.f "words.setBytes" S.seed)
    (S.given [(K.first, c.1.2)]).ecdh K (c.1.1, c.2) key

def parse : RTree δ := .fork [("len", [S.inp 0])] (S.f "!=" [S.f "len" [S.inp 0], S.num K.size]) (.ret [] [S.num 1]) .more
def cleared : List δ := S.num 256 :: .replicate 256 (S.num 0)
def pointClears : RTree δ := (S.point K [S.inp 0]).bind fun v => .ret [] (v ++ S.cleared)
def ecdhClears (t : RTree δ) : RTree δ := t.bind fun v => .ret [] (v ++ S.cleared)
def signClears : RTree δ := (S.sign K).bind fun _ => .ret [] S.cleared

def inv (a : α) : α := S.set (S.f "modulus.inverse" [S.num K.p, S.get a, S.num 1])
def invNeeds (a : α) : Needs δ := [("modulus.inverse", [S.num K.p, S.get a, S.num 1]), ("set", [S.f "modulus.inverse" [S.num K.p, S.get a, S.num 1]])]

def combOf (secret : Nat) (factor : Option δ) (a b : δ) : RTree δ :=
  let (k3, k216, x, y) := (S.set (S.num 3), S.set (S.num 216), S.set a, S.set b)
  let c := S.toOps.kept (S.inv K) k3 k216 K.shape x y (factor.map S.set)
  let t := S.together k3 k216 K.shape x y
  let cubes := t.2.2 :: (List.range K.shape.count).map fun m => (S.tabled K.shape (S.affine t (S.inv K t.2.2)) m).2.2
  let parts := c.2.zipIdx.map fun x => S.table secret (K.len x.2) x.1
  let h := S.table 0 K.headLen [c.1.1, c.1.2]
  .ret (S.starts factor.toList ++ cubes.flatMap (S.invNeeds K) ++ h.2 ++ parts.flatMap (·.2)) (S.num K.entry :: h.1 :: S.num parts.length :: parts.map (·.1))
def comb (secret : Nat) (factor : Option δ) : RTree δ := S.decoded K (S.inp 6) .more (S.combOf K secret factor)
def seenComb (secret : Nat) : RTree δ :=
  S.decoded K (S.inp 6) (.ret [] ([0, 4, 0, 0, 0, 0, 0].map S.num)) fun x y =>
    let c := S.seenAs K secret x y (S.inp 7)
    .ret c.2 [S.num K.entry, S.num 4, S.get c.1.1.1.1, S.get c.1.1.1.2, S.get c.1.1.2.1, S.get c.1.1.2.2, S.num 1, c.1.2]

/-! The nonce: values with the conditions of the calls that make them. -/
def write (s : δ) (l : List δ) : δ × Needs δ := let a := s :: S.num l.length :: l; (S.f "hashWrite" a, [("hashWrite", a)])
def save (s : δ) : List δ × Needs δ := ((List.range 204).map (S.call "hashSave" · [S.num 204, s]), [("hashSave", [S.num 204, s])])
def load (l : List δ) : δ × Needs δ := (S.f "hashLoad" (S.num 204 :: l), [("hashLoad", S.num 204 :: l)])
def finish (h : Nat) (state : List δ) (taken : Nat) (m : List δ) : List δ × Needs δ :=
  let n := taken + m.length
  let s := S.load state
  let s' := S.write s.1 (m ++ S.num 128 :: .replicate ((128 - (n + 17) % 128) % 128 + 14) (S.num 0) ++ [S.num (8 * n / 256 % 256), S.num (8 * n % 256)])
  (((S.save s'.1).1.drop 4).take h, s.2 ++ s'.2 ++ (S.save s'.1).2)
def pad (k : List δ) (x : Nat) : List δ × Needs δ :=
  let w := S.write (S.f "hashReset" []) (k.map (fun b => S.f "^" [b, S.num x]) ++ .replicate (128 - k.length) (S.num x))
  ((S.save w.1).1, k.map (fun b => ("^", [b, S.num x])) ++ w.2 ++ (S.save w.1).2)
def keyed (k : List δ) : (List δ × List δ) × Needs δ := (((S.pad k 0x36).1, (S.pad k 0x5c).1), (S.pad k 0x36).2 ++ (S.pad k 0x5c).2)
def mac (h taken : Nat) (pads : List δ × List δ) (a b : List δ) : List δ × Needs δ :=
  let inner := S.finish h pads.1 taken (a ++ b)
  ((S.finish h pads.2 128 inner.1).1, inner.2 ++ (S.finish h pads.2 128 inner.1).2)

def nonce (h : Nat) (further := 32) : RTree δ :=
  let key := S.num K.size :: (List.range K.size).map fun i => S.inp (400 + i)
  let d := S.f "words.setBytes" key
  let x := S.bytes K (S.kept d)
  let rest := S.bytes K (S.inp 0) ++ (List.range further).map fun i => S.inp (500 + i)
  let ones := List.replicate h (S.num 1)
  let p0 := S.keyed []
  let k1 := S.mac h 128 p0.1 ones (S.num 0 :: x ++ rest)
  let p1 := S.keyed k1.1
  let v1 := S.mac h 128 p1.1 ones []
  let k2 := S.mac h 128 p1.1 v1.1 (S.num 1 :: x ++ rest)
  let p2 := S.keyed k2.1
  let v2 := S.mac h 128 p2.1 v1.1 []
  let v3 := S.mac h 128 p2.1 v2.1 []
  let v4 := S.mac h 128 p2.1 v3.1 []
  let t := S.num K.size :: (v3.1 ++ v4.1).take K.size
  .ret (("words.fillBytes", [S.inp 0, S.num K.size]) :: ("curve.leftmost", t) :: ("words.setBytes", key) :: S.keeps d :: ("words.fillBytes", [S.kept d, S.num K.size]) :: p0.2 ++ k1.2 ++ p1.2 ++ v1.2 ++
      k2.2 ++ p2.2 ++ v2.2 ++ v3.2 ++ v4.2 ++ (S.write (S.f "hashReset" []) (.replicate 128 (S.num 0))).2)
    (S.f "curve.leftmost" t :: S.num 2 :: [204, 204, 204, 64, 64, 176, 264].flatMap fun n => S.num n :: .replicate n (S.num 0))

/-! The exported functions, one after the other -/
/-- What `comb` has returned, as the inputs from `a` on and the head as `b`. -/
def tables (a b : Nat) (v : List δ) : List (Nat × δ) :=
  (List.range K.shape.count).map (fun m => (a + m, v.getD (3 + m) (S.num 0))) ++ [(b, v.getD 1 (S.num 0))]
def digits256 (x : Nat) : List δ := S.num K.size :: (List.range K.size).map fun i => S.num (x / 256 ^ (K.size - 1 - i) % 256)
def base (secret : Nat) : RTree δ := S.onCurve K (S.digits256 K K.gx) (S.digits256 K K.gy) .more (S.combOf K secret none)
def flagged (yes no : RTree δ) : RTree δ := .fork [] (S.f "==" [S.inp 5, S.num 1]) yes no
def wholeVerify : RTree δ :=
  (S.base K 0).bind fun g => S.flagged (.ret [] [S.num 0, S.num 1]) <| (S.comb K 0 none).bind fun t =>
    ((S.given (S.tables K K.first K.head g ++ S.tables K 200 310 t)).verifyKept K).bind fun v => .ret [] (v ++ [S.num 0])
def wholeVerifyOnce (K' : Consts) : RTree δ :=
  (S.base K 0).bind fun g => .fork [("len", [S.inp 1])] (S.f "!=" [S.f "len" [S.inp 1], S.num (2 * K.size)]) (.ret [] [S.num 0]) <| S.flagged (.ret [] [S.num 0]) <|
    (S.given (S.tables K K.first K.head g)).verifyOnce K K'

def drawn (a : Nat) : List δ := (List.range K.size).map fun i => S.inp (a + i)
/-- `parsePrivateKey` on single bytes. -/
def parsed (_ : Nat) (x : List δ) (no : RTree δ) (yes : δ → RTree δ) : RTree δ :=
  let d := S.f "words.setBytes" (S.num K.size :: x)
  .fork [("words.setBytes", S.num K.size :: x)] (S.f "==" [S.f "modulus.inRange" [S.num K.n, d], S.num 0]) no <|
    (yes (S.f "modulus.mul" [S.num K.n, d, S.num K.rr])).needing [("modulus.mul", [S.num K.n, d, S.num K.rr])]

def wholeSign (h : Nat) : RTree δ :=
  let left := S.f "curve.leftmost" [S.inp 0]
  let e := S.f "modulus.reduce" [S.num K.n, left]
  let no := RTree.ret [] [S.num 0, S.num 1]
  (S.base K 1).bind fun g => S.parsed K h (S.drawn K 400) no fun d => ((S.given [(0, e)]).nonce K h).bind fun v =>
    .fork [("len", [S.inp 0])] (S.f "==" [S.f "len" [S.inp 0], S.num 0]) no <|
      ((S.given ((0, v.headD e) :: (1, e) :: (2, d) :: S.tables K K.first K.head g)).sign K).needing
        [("curve.leftmost", [S.inp 0]), ("modulus.reduce", [S.num K.n, left])]
def wholeEcdh (h : Nat) : RTree δ :=
  S.parsed K h (S.drawn K 400) (.ret [] [S.num 0, S.num 1]) fun _ =>
    ((S.comb K 1 (some (S.f "words.setBytes" S.seed))).needing [("words.setBytes", S.seed)]).bind fun t =>
    let T := S.given (S.tables K K.first K.head t)
    T.ecdh K (T.head K) (S.num K.size :: S.drawn K 400)
def wholeEcdhOnce (h : Nat) (bytes : Bool) : RTree δ :=
  S.parsed K h (S.drawn K 400) (.ret [] [S.num 0, S.num 1]) fun _ => S.ecdhOnce K (if bytes then .ret [] [S.num 0, S.num 1] else .more) (S.num K.size :: S.drawn K 400)
def wholePublic (h : Nat) : RTree δ :=
  (S.base K 1).bind fun g => S.parsed K h (S.drawn K 400) (.ret [] [S.num 0]) fun _ =>
    ((S.given (S.tables K K.first K.head g)).point K (S.num K.size :: S.drawn K 400)).bind fun q => .fork [] (S.f "!=" [q.getD 1 (S.num 0), S.num 4]) .more (.ret [] q)
def shown (h : Nat) (x : List δ) (d : δ) : RTree δ :=
  ((S.given ((x.zipIdx.map fun y => (400 + y.2, y.1)) ++ ((List.range 32).map fun i => S.inp (800 + i)).zipIdx.map fun y => (500 + y.2, y.1))).nonce K h).bind fun v =>
    .ret [S.keeps d] (S.kept d :: S.num K.size :: S.bytes K (S.kept (S.f "words.setBytes" (S.num K.size :: x))) ++ [S.num 0, v.getD 0 (S.num 0)])
def copied (h : Nat) : RTree δ :=
  S.flagged (.ret [] [S.num 0, S.num 0, S.num 1, S.num 0]) (S.parsed K h (S.drawn K 400) (.ret [] [S.num 0, S.num 0, S.num 1, S.num 0]) (S.shown K h (S.drawn K 400)))
def outside (h : Nat) : RTree δ :=
  S.flagged (.ret [] [S.num 0, S.num 0, S.num 1, S.num 0]) (S.parsed K h (.replicate K.size (S.num 0)) (.ret [] [S.num 0, S.num 0, S.num 1, S.num 0]) fun _ => .more)
def generate (h mask : Nat) : Nat → Nat → RTree δ
  | 0, _ => .more
  | k + 1, a =>
    let x := S.f "&" [S.inp a, S.num mask] :: (S.drawn K a).drop 1
    RTree.needing (S.lengths K) <| S.parsed K h x (generate h mask k (a + 100)) fun d => (S.point K (S.num K.size :: x)).bind fun q =>
      .fork [] (S.f "!=" [q.getD 1 (S.num 0), S.num 4]) .more <| (S.shown K h x d).bind fun v => .ret [] (v ++ q)
/-- `raw` and `toDER`: f fills n bytes. -/
def filling (f : String) (n : Nat) (x : List δ) : δ × Needs δ :=
  let a := S.num n :: .replicate n (S.num 0) ++ x
  let b := S.num n :: (List.range n).map (S.call f · a)
  let c := [S.f "bytes" b, S.num 0, S.call f n a]
  (S.f "cut" c, [(f, a), ("bytes", b), ("cut", c)])
def fromDER (t : Sig α δ → RTree δ) : RTree δ :=
  let r := S.filling "readDER" (2 * K.size) [S.inp 1]
  (t (S.given [(1, r.1)])).needing r.2
def verifyDER : RTree δ := S.fromDER K (·.verifyKept K)
def verifyDEROnce (K' : Consts) : RTree δ := S.fromDER K fun T =>
  .fork [("len", [T.inp 1])] (T.f "!=" [T.f "len" [T.inp 1], T.num (2 * K.size)]) (.ret [] [T.num 0]) <| T.flagged (.ret [] [T.num 0]) (T.verifyOnce K K')
/-- `Sign` with random bytes, or without for a digest of the curve's hash function. -/
def signDER (h : Nat) (fixed : Bool) : RTree δ :=
  let left := S.f "curve.leftmost" [S.inp 0]
  let e := S.f "modulus.reduce" [S.num K.n, left]
  let no := RTree.ret [] [S.num 0, S.num 1]
  RTree.needing (S.lengths K) <| S.parsed K h (S.drawn K 400) no fun d => ((S.given [(0, e)]).nonce K h (if fixed then 0 else 32)).bind fun v =>
    .fork [("len", [S.inp 0])] (S.f (if fixed then "!=" else "==") [S.f "len" [S.inp 0], S.num (if fixed then h else 0)]) no <|
      (((S.given [(0, v.headD e), (1, e), (2, d)]).sign K).needing [("curve.leftmost", [S.inp 0]), ("modulus.reduce", [S.num K.n, left])]).bind fun w =>
        if w.length = 2 then .ret [] w else let r := S.filling "writeDER" (2 * K.size + 9) w.dropLast; .ret r.2 [r.1, S.num 0]
def equal : RTree δ :=
  let x (i : Nat) := S.f "words.setBytes" [S.inp i]
  .ret [("words.setBytes", [S.inp 0]), ("words.setBytes", [S.inp 1]), S.keeps (x 0), S.keeps (x 1)]
    [S.num 0, S.num 0, S.f "==" [S.f "words.isZero" [S.f "words.sub" [S.kept (x 0), S.kept (x 1)]], S.num 1]]
def others : RTree δ := .ret [] (.replicate 10 (S.num 1))

end Sig

end NistP.GoSmall.Trace
