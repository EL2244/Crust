import NistP.Small.Check.Tape
import NistP.SmallBase.Check.Windows
import NistP.Small.Check.ExtraHalves
import NistP.Small.Check.ExtraBatch
/-! # What the programs are expected to give (not trusted: Small/End.lean) -/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace

structure Consts where
  size : Nat
  p : Nat
  n : Nat
  half : Nat
  rr : Nat
  halfY : Nat
  shape : Nat → Shape
  offset : Nat → Nat
  bare : Nat      -- the offset of the public comb without its start
  b : Nat
  bits : Nat
  windows : Nat
  top : Bool      -- the sum of two public combs begins at the top column
  apart : Bool      -- the sign of N is applied after the table lookup
  base : Bool      -- there are routines for BASE and TIMES; with divisions BASE gives fractions over Z
  times : Bool
  hom : Bool
  opens : Bool      -- verification has routines of its own
  stride : Nat      -- the length of each of eight digests
  method : Nat      -- of ECDH
  extra : Nat → Nat      -- its offset, minus the square of the number at which the last addition fails, and 2^540 − 1
def Consts.sums (K : Consts) : Bool := K.base && !(K.hom && K.bits == 521)

def Dump.consts (D : Dump) (apart : Bool := false) : Consts :=
  ⟨D.form.size, D.constant 0, D.constant 4, D.constant 8, D.constant 9, D.constant 12, fun i => (D.comb i).shape, fun i => D.constant (D.comb i).offset,
    D.constant 16, D.b, D.form.bits, D.windows, D.top, apart, D.has 2, D.has 3, D.divides, D.has 6, D.stride, D.method,
    fun i => ((D.extra.drop (9 * i)).take 9).foldr (· + 2 ^ 64 * ·) 0⟩
def Consts.chain (K : Consts) : Chain := Chain.all.getD (K.method - 1) default

abbrev Needs (δ : Type) := List (String × List δ)

namespace Expect
variable {α δ : Type} (S : Sig α δ) (K : Consts)

def f (name : String) (l : List δ) : δ := S.call name 0 l
def set (d : δ) : α := S.cast (f S "set" [d])
def load (h : Nat) : δ := f S "load" ((List.range K.size).map (S.call "items" · [S.inp h]))
def check (ok a : δ) : δ := f S "check" [ok, a, S.num K.n]
def all : δ := S.num (2 ^ 64 - 1)
def wmul (a b : δ) : δ := f S "mul" [S.num K.n, a, b]
def reduce (a : δ) : δ := f S "reduce" [S.num K.n, a]
def bytes (ok a : δ) : List δ := (List.range K.size).map (S.call "store" · [ok, a, S.num K.size])
def digit (s : Shape) (u : δ) (m j : Nat) : δ := S.call "digits" j [S.num s.columns, S.num (s.first m), S.num (s.first (m + 1) - 1), u]
def opening : Needs δ := [("set", [S.num 0]), ("set", [S.num 1])]
def fine : Needs δ := [("status", [all S])]

/-- The digit of the start -/
def nought : δ := S.call "digits" 0 [S.num 1, S.num 0, S.num 0, S.num 1]

/-- Table and digit of each point of a secret sum. -/
def picks (i : Nat) (u : δ) : List (Nat × δ) :=
  let s := K.shape i
  if i = 2 ∧ K.windows ≠ 0 then (List.range K.windows).map fun j => (0, S.call "windows" j [S.num ((K.windows + 15) / 16 * 16), u]) else
  (List.range (s.count * s.columns)).map fun k => (k / s.columns, digit S s u (k / s.columns) (k % s.columns))
def starts (i : Nat) : List (Nat × δ) := if i = 2 ∨ (K.shape i).join ≠ 0 then [] else [((K.shape i).count, nought S)]

def found (l : List (Nat × δ)) : Needs δ := l.flatMap fun x => [("scan.x", [S.inp (100 + 2 * x.1), x.2]), (if K.apart then "scan.x" else "scan.n", [S.inp (101 + 2 * x.1), x.2])]
def points (l : List (Nat × δ)) : List (α × α) := l.map fun x => (S.cast (f S "scan.x" [S.inp (100 + 2 * x.1), x.2]),
  if K.apart then S.mul (S.cast (f S "scan.x" [S.inp (101 + 2 * x.1), x.2])) (S.cast (f S "sign" [x.2, S.get (S.cast (f S "scan.x" [S.inp (101 + 2 * x.1), x.2]))])) else S.cast (f S "scan.n" [S.inp (101 + 2 * x.1), x.2]))
def signs (i : Nat) (k : δ) : δ := f S "add" [k, S.num (K.offset i)]
/-- F² and F³ for the scale F in T2 -/
def factor : α × α := let a := set S (S.inp 12); (S.mul a a, S.mul a (S.mul a a))
def factorNeeds (on : Bool) : Needs δ := if on then [("set", [S.inp 12])] else []
def head (l : List (α × α)) : α × α := l.headD (S.zero, S.zero)
def pair (h : Nat) : α × α := (S.cast (S.inp h), S.cast (S.inp (h + 1)))
def sum (i : Nat) (k : δ) : (α × α) × α × α :=
  let r := if i = 2 ∧ K.windows ≠ 0 then S.ladder (points S K (picks S K i (signs S K i k))) (pair S 24).1
    else if (K.shape i).join = 1 then S.topSum (K.shape i).columns (points S K (picks S K i (signs S K i k))) else if (K.shape i).join ≠ 0 then S.twoSums (K.shape i).columns (points S K (picks S K i (signs S K i k)))
    else S.rowsSum (K.shape i).columns (if i = 2 then pair S 26 else head S (points S K (starts S K i))) (points S K (picks S K i (signs S K i k)))
  if i = 2 then (r.1, S.raise r.2 (pair S 24)) else if i = 3 then (r.1, S.raise r.2 (factor S)) else r
def looked (i : Nat) (k : δ) : Needs δ := found S K (picks S K i (signs S K i k) ++ starts S K i)
def inverse (z : α) : δ := f S "inverse" [S.num K.p, S.get z]

/-- What is inverted: 2F³ if y is wanted, else F². -/
def under (i : Nat) (k : δ) (y : Bool) : α := if y then S.dbl (sum S K i k).2.2 else (sum S K i k).2.1

def multiple (i : Nat) (k : δ) (y : Bool) : δ × δ :=
  let r := sum S K i k
  let v := set S (inverse S K (under S K i k y))
  let q := head S (S.affine ([r.1], S.dbl r.2.1, S.dbl r.2.2) v)
  if y then (S.get q.1, S.get q.2) else (S.get (S.mul r.1.1 v), S.num 0)

def multipleNeeds (i : Nat) (k : δ) (y : Bool) : Needs δ :=
  let z := under S K i k y
  [("inverse", [S.num K.p, S.get z]), ("set", [inverse S K z])] ++ factorNeeds S (i == 3) ++ looked S K i k

def guard (ok : δ) (i : Nat) (k : δ) (y : Bool) : δ := f S "check" [ok, S.get (under S K i k y), S.num K.p]

def times (i : Nat) (y : Bool) : RTree δ :=
  let d := load S K 0
  let k := wmul S K d (S.num K.half)
  let ok := guard S K (check S K (all S) d) i k y
  let q := multiple S K i k y
  .ret ([("mul", [S.num K.n, d, S.num K.half]), ("status", [ok]), ("store", [ok, q.1, S.num K.size]), ("store", [ok, q.2, S.num K.size])] ++ opening S ++ multipleNeeds S K i k y)
    (f S "status" [ok] :: bytes S K ok q.1 ++ if y then bytes S K ok q.2 else [])

def sign : RTree δ :=
  let n := S.num K.n
  let d := load S K 0
  let k := load S K 1
  let dr := wmul S K (S.num K.rr) d
  let h := wmul S K (S.num K.half) k
  let x := (multiple S K 1 h false).1
  let r := reduce S K x
  let a := f S "add" [wmul S K dr r, reduce S K (S.inp 12)]
  let w := f S "inverse" [n, h]
  let s := wmul S K (reduce S K a) w
  let ok := check S K (check S K (guard S K (check S K (check S K (all S) d) k) 1 h false) r) s
  .ret ([("mul", [n, S.num K.rr, d]), ("mul", [n, S.num K.half, k]), ("reduce", [n, x]), ("mul", [n, dr, r]), ("reduce", [n, S.inp 12]), ("reduce", [n, a]),
      ("inverse", [n, h]), ("mul", [n, reduce S K a, w]), ("status", [ok]), ("store", [ok, r, S.num K.size]), ("store", [ok, s, S.num K.size])] ++
      opening S ++ multipleNeeds S K 1 h false)
    (f S "status" [ok] :: bytes S K ok r ++ bytes S K ok s)

def scalars : RTree δ :=
  let n := S.num K.n
  let r := load S K 0
  let s := load S K 1
  let w := f S "inverse" [n, s]
  let e := reduce S K (S.inp 12)
  let ok := check S K (check S K (all S) r) s
  .ret ([("inverse", [n, s]), ("reduce", [n, S.inp 12]), ("mul", [n, e, w]), ("mul", [n, w, r]), ("status", [ok])] ++ opening S)
    [f S "status" [ok], r, wmul S K w r, wmul S K e w, S.get S.zero, S.get S.one]

/-- The digits of the public comb for the number that is input h, with this offset -/
def digits (h offset : Nat) : List δ :=
  let s := K.shape 0
  (List.range (s.count * s.columns)).map fun k => digit S s (f S "add" [S.inp h, S.num offset]) (k / s.columns) (k % s.columns)
/-- The points that pick gave -/
def given (sides : Nat) : List (α × α) :=
  let n := sides * (K.shape 0).count * (K.shape 0).columns
  (List.range n).map fun i => (S.cast (S.inp (1000 + i)), S.cast (S.inp (1000 + (n + i))))

def prepared : RTree δ := .ret (fine S) (f S "status" [all S] :: digits S K 12 (if K.top then K.bare else K.offset 0) ++ digits S K 11 K.bare ++ if K.top then [] else [nought S])

def preparedSum : RTree δ :=
  let r := if K.top then S.topSum (K.shape 0).columns (given S K 2) else S.rowsSum (K.shape 0).columns (pair S 30) (given S K 2)
  .ret (fine S) [f S "status" [all S], S.get r.2.1, S.get r.1.1, S.get r.2.1]

def onceKey : RTree δ :=
  let k := S.inp 11
  let r := sum S K 2 k
  .ret (fine S ++ looked S K 2 k) [f S "status" [all S], S.get r.1.1, S.get r.1.2, S.get r.2.1, S.get r.2.2]

def onceDigits : RTree δ := .ret (fine S) (f S "status" [all S] :: digits S K 12 (K.offset 0) ++ [nought S])

def onceG : RTree δ :=
  let r := S.rowsSum (K.shape 0).columns (pair S 30) (given S K 1)
  let z := pair S 22
  let a := S.raise (pair S 20) r.2
  let b := S.raise r.1 z
  let t := S.adds false [(a, b)] [S.raise z r.2]
  let ok := f S "check" [all S, S.get (S.raise z r.2).1, S.num K.p]
  .ret [("status", [ok])] [f S "status" [ok], S.get (S.sub b.2 a.2), S.get (head S t.2.1).1, S.get (head S t.1).1, S.get (head S t.2.1).1]

def halve (a : δ) : δ := wmul S K a (S.num K.half)
def bothDigits : RTree δ :=
  let a := f S "add" [S.inp 11, S.num 0]
  let on {γ : Type} (l : List γ) := if K.windows = 0 then [] else l
  .ret (fine S ++ on [("mul", [S.num K.n, a, S.num K.half]), ("mul", [S.num K.n, halve S K a, S.num K.half])]) (f S "status" [all S] :: digits S K 12 K.bare ++ [nought S] ++ on [halve S K (halve S K a)])

def bothSum : RTree δ :=
  let k := S.inp (if K.windows = 0 then 11 else 13)
  let ks := points S K (picks S K 2 (signs S K 2 k))
  let r := if K.windows = 0 then S.bothSum (K.shape 0).columns (given S K 1) (pair S 26) (pair S 24) ks else S.bothWindows (K.shape 0).columns (given S K 1) (pair S 24) ks
  .ret (fine S ++ looked S K 2 k) [f S "status" [all S], S.get r.2.1, S.get r.1.1, S.get r.2.1]

def compare : RTree δ :=
  .ret (("set", [S.inp 10]) :: fine S) [f S "status" [all S], S.get (S.sub (S.cast (S.inp 20)) (S.mul (set S (S.inp 10)) (S.cast (S.inp 22)))), S.get (S.cast (S.inp 22))]

/-! The comb writers -/

def coordinates (l : List (α × α)) : List δ := l.flatMap fun q => [S.get q.1, S.get q.2]

def entered : List α × α := let y := set S (S.inp 11); S.entry6 (set S (S.inp 10)) (S.add y y)
def off : α := S.sub (entered S).2 (set S (S.inp 13))
def offNeeds : Needs δ := [("set", [S.inp 10]), ("set", [S.inp 11]), ("set", [S.inp 13])] ++ opening S ++ fine S
/-- The first run of a writer. -/
def onCurve : RTree δ := .ret (offNeeds S) [S.get (off S)]
def state (l : List α) : Plane α := S.plane (l.getD 0 S.zero) (l.getD 1 S.zero) (l.getD 2 S.zero) (l.getD 3 S.zero)
/-- What ON_CURVE leaves for ONCE_COMB -/
def left : List α := if K.windows = 0 then (entered S).1 else let x := set S (S.inp 10); let y := set S (S.inp 11); let n := S.add y y; [x, n, S.mul x x, S.mul n n]
def once (l : List α) : List δ :=
  let c := if K.windows = 0 then S.onceComb (K.shape 2) (state S l) (set S (S.inp 12)) else S.windowComb (l.getD 0 S.zero, l.getD 1 S.zero) (set S (S.inp 12))
  coordinates S (c.1 ++ [c.2.1, c.2.2])

def writer (i : Nat) : RTree δ :=
  let p := state S (entered S).1
  let l := S.keptComb (K.shape i) p
  let over (l : List (α × α)) := if i = 3 then l.map (S.raise · (factor S)) else l
  .ret (offNeeds S ++ factorNeeds S (2 ≤ i) ++
      if i = 2 then [] else l.flatMap fun c => [("inverse", [S.num K.p, S.get c.2.2]), ("set", [inverse S K c.2.2])])
    (S.get (off S) :: if i = 2 then once S K (left S K) else l.flatMap fun c => coordinates S (over (S.affine c (set S (inverse S K c.2.2)))))

def curveTest : RTree δ := .ret (offNeeds S) ([f S "status" [all S], S.get (off S), S.get S.zero, S.get S.one] ++ (left S K).map S.get)
def onceComb : RTree δ := .ret (("set", [S.inp 12]) :: fine S) (f S "status" [all S] :: once S K ([40, 41, 42, 43].map fun h => S.cast (S.inp h)))

/-! ECDH by a method, whose three numbers are inputs 11, 16 and 17 -/

/-- The digit for the places from lo to top of u, read from the words that hold them -/
def digitIn (u : δ) (lo top : Nat) : δ :=
  S.call "digits" 0 [S.num 1, S.num (lo % 64), S.num (top - lo / 64 * 64), f S "ext" [u, S.num (lo / 64 * 64), S.num (64 * (top / 64 - lo / 64 + 1))]]
def windowPicks (k : δ) : List (Nat × δ) :=
  let h := K.chain
  let c := h.columns K.bits
  (List.range (h.tables * c)).map fun i => let p := h.place K.bits (i / c) (i % c); (i / c, digitIn S (f S "add" [k, S.inp 11]) p (p + h.teeth - 1))
def squared (k : δ) : δ := f S "add" [wmul S K (f S "add" [k, S.num 0]) k, S.inp 16]
/-- Entry 0 of the first table, negated if k² is the square of the number at which the last addition fails, and as it is -/
def choice (k : δ) : List (Nat × δ) :=
  if K.chain.selected then [(0, digitIn S (f S "add" [reduce S K (squared S K k), S.inp 17]) 540 540), (0, S.call "digits" 0 [S.num 3, S.num 0, S.num 0, S.num 1])] else []
def windowed (k : δ) : α × α :=
  let e := points S K (choice S K k)
  S.windowSum K.chain (K.chain.columns K.bits) (points S K (windowPicks S K k)) (pair S 24) (S.nth e 0).2 (S.nth e 1).2

def byMethod : RTree δ :=
  let d := load S K 0
  let k := wmul S K d (S.num K.half)
  let r := windowed S K k
  let ok := f S "check" [check S K (all S) d, S.get r.2, S.num K.p]
  let x := S.get (S.mul r.1 (set S (inverse S K r.2)))
  .ret ([("mul", [S.num K.n, d, S.num K.half]), ("status", [ok]), ("store", [ok, x, S.num K.size]), ("inverse", [S.num K.p, S.get r.2]), ("set", [inverse S K r.2])] ++
      (if K.chain.selected then [("mul", [S.num K.n, f S "add" [k, S.num 0], k]), ("reduce", [S.num K.n, squared S K k])] else []) ++ opening S ++ found S K (windowPicks S K k ++ choice S K k))
    (f S "status" [ok] :: bytes S K ok x)

/-- The 32 points of the tables and their (F², F³), from what ON_CURVE has left -/
def tablesOf (l : List α) : List (α × α) × α × α :=
  let z := set S (S.inp 12)
  let p := (l.getD 0 S.zero, l.getD 1 S.zero)
  if K.chain.tables = 1 then let c := if K.windows = 0 then S.onceComb ⟨1, 6, 1, 0, 0⟩ (state S l) z else S.windowComb p z; (c.1, c.2.2)
  else S.windowTables K.chain K.bits (state S (if K.windows = 0 then l else (S.entry6 p.1 p.2).1)) z
def windowTables : RTree δ :=
  let c := tablesOf S K ([40, 41, 42, 43].map fun h => S.cast (S.inp h))
  .ret (("set", [S.inp 12]) :: fine S) (f S "status" [all S] :: coordinates S (c.1 ++ [c.2]))
/-- Table and entry of these points -/
def windowPlaces : List (Nat × Nat) := if K.chain.tables = 1 then sixPlaces.map (0, ·) else K.chain.places

/-! The programs of public.h on combs of several points -/

def across : Nat := (K.bits + 5) / 6
/-- The state at place i of the stash -/
def stashed (i : Nat) : Plane α := state S ((List.range 4).map fun j => S.cast (S.inp (40 + (4 * i + j))))
def bases : RTree δ :=
  let c := S.onceFrom ((List.range 7).map (stashed S)) (set S (S.inp 12))
  .ret (("set", [S.inp 12]) :: fine S) (f S "status" [all S] :: coordinates S (c.1 ++ [c.2.1, c.2.2]))
def halves : RTree δ := .ret (fine S) (f S "status" [all S] :: digits S K 12 K.bare ++ [nought S])
def spans : List (Nat × δ) := (List.range (across K)).map fun j => (0, digit S ⟨across K, 6, 1, 0, 0⟩ (f S "add" [S.inp 11, S.num 0]) 0 j)
def halvesSum : RTree δ :=
  let r := S.bothSum (K.shape 0).columns (given S K 1) (pair S 26) (pair S 24) (points S K (spans S K))
  .ret (fine S ++ found S K (spans S K)) [f S "status" [all S], S.get r.2.1, S.get r.1.1, S.get r.1.2, S.get r.2.1, S.get r.2.2]
def equal : RTree δ :=
  let a := S.sub (S.mul (set S (S.inp 10)) (S.cast (S.inp 22))) (S.cast (S.inp 20))
  let b := S.sub (S.mul (S.dbl (set S (S.inp 11))) (S.cast (S.inp 23))) (S.cast (S.inp 21))
  .ret (("set", [S.inp 10]) :: ("set", [S.inp 11]) :: fine S) [f S "status" [all S], S.get (S.add (S.mul a a) (S.mul b b)), S.get (S.cast (S.inp 22))]
/-- ONCE_G_SUM, with all of the sum shown -/
def onceAll : RTree δ :=
  let r := S.rowsSum (K.shape 0).columns (pair S 30) (given S K 1)
  let z := pair S 22
  let a := S.raise (pair S 20) r.2
  let b := S.raise r.1 z
  let t := S.adds false [(a, b)] [S.raise z r.2]
  let ok := f S "check" [all S, S.get (S.raise z r.2).1, S.num K.p]
  .ret [("status", [ok])] [f S "status" [ok], S.get (S.sub b.2 a.2), S.get (head S t.2.1).1, S.get (head S t.1).1, S.get (head S t.1).2, S.get (head S t.2.1).1, S.get (head S t.2.1).2]
/-- The piece that `bases` writes for point j of count -/
def piece (count j : Nat) : RTree δ :=
  let l := [40, 41, 42, 43].map fun h => S.cast (S.inp h)
  let p := state S (if K.windows = 0 then l else (S.entry6 (l.getD 0 S.zero) (l.getD 1 S.zero)).1)
  .ret (fine S) (f S "status" [all S] :: (S.share (across K) (6 / count) (j == 0) p).flatMap fun q => [S.get q.σ, S.get q.η, S.get q.t, S.get (S.add q.w q.σ)])

/-- Table and place of what the writer gives, in order. -/
def places (s : Shape) (once : Bool) : List (Nat × Nat) := if once then sixPlaces.map (0, ·) else s.places

/-! The programs on eight -/

/-- Number i of those that lie in a row in input h -/
def item (h i : Nat) : δ := f S "load" ((List.range K.size).map fun j => S.call "items" (K.size * i + j) [S.inp h])
/-- A number that has been an element on the way -/
def held (d : δ) : δ := S.get (set S d)
def checks (ok : δ) (l : List δ) : δ := l.foldl (check S K) ok
def eight : List Nat := List.range 8

def halfOf (h i : Nat) : δ := wmul S K (item S K h i) (S.num K.half)
def sums8 (h : Nat) : List ((α × α) × α × α) := eight.map fun i => sum S K 1 (halfOf S K h i)
/-- What is inverted together, for the sums l: the F³ if y is wanted, else the F² -/
def unders (l : List ((α × α) × α × α)) (y : Bool) : List α × α := S.cofactors (l.map fun r => if y then r.2.2 else r.2.1)
def inverses (u : List α × α) : List α := u.1.map (S.mul · (set S (inverse S K u.2)))
def guard8 (h : Nat) (z : α) : δ := f S "check" [checks S K (all S) (eight.map (item S K h)), S.get z, S.num K.p]
def needs8 (h : Nat) (z : α) : Needs δ :=
  [("inverse", [S.num K.p, S.get z]), ("set", [inverse S K z])] ++ opening S ++
    eight.flatMap fun i => ("mul", [S.num K.n, item S K h i, S.num K.half]) :: looked S K 1 (halfOf S K h i)
def stored (ok : δ) (l : List δ) : Needs δ := ("status", [ok]) :: l.map fun a => ("store", [ok, a, S.num K.size])

def points8 (l : List ((α × α) × α × α)) (w : List α) : List δ := (List.zipWith (fun (r : (α × α) × α × α) v => let u := S.mul r.2.1 v
  [S.get (S.mul r.1.1 (S.mul u u)), S.get (S.mul (S.mul r.1.2 v) (set S (S.num K.halfY)))]) l w).flatten
def keys8 : RTree δ :=
  let l := sums8 S K 0
  let u := unders S l true
  let ok := guard8 S K 0 u.2
  let q := points8 S K l (inverses S K u)
  .ret (("set", [S.num K.halfY]) :: stored S K ok q ++ needs8 S K 0 u.2) (f S "status" [ok] :: q.flatMap (bytes S K ok))

def nonce (i : Nat) : δ := held S (item S K 1 i)
/-- The product of the nonces up to i, over R^i -/
def product : Nat → δ
  | 0 => nonce S K 0
  | i + 1 => wmul S K (product i) (nonce S K (i + 1))
def allNonces : δ := f S "add" [product S K 7, S.num 0]
def halfInverse : δ := f S "inverse" [S.num K.n, allNonces S K]
/-- R over the product up to 7 - j -/
def rest : Nat → δ
  | 0 => reduce S K (f S "add" [halfInverse S K, halfInverse S K])
  | j + 1 => wmul S K (rest j) (nonce S K (7 - j))
def xs8 (l : List ((α × α) × α × α)) (w : List α) : List δ := List.zipWith (fun (r : (α × α) × α × α) v => S.get (S.mul r.1.1 v)) l w
def dr8 (i : Nat) : δ := wmul S K (item S K 0 i) (S.num K.rr)
def a8 (x : δ) (i : Nat) : δ := f S "add" [wmul S K (dr8 S K i) (reduce S K x), S.get (S.cast (S.inp (50 + i)))]
def b8 (x : δ) (i : Nat) : δ := if i = 0 then reduce S K (a8 S K x i) else wmul S K (reduce S K (a8 S K x i)) (held S (product S K (i - 1)))
def s8 (x : δ) (i : Nat) : δ := wmul S K (b8 S K x i) (rest S K (7 - i))
def signNeeds (x : δ) (i : Nat) : Needs δ :=
  let n := S.num K.n
  [("set", [item S K 1 i]), ("mul", [n, product S K (i - 1), nonce S K i]), ("set", [product S K i]), ("mul", [n, item S K 0 i, S.num K.rr]), ("reduce", [n, x]), ("set", [reduce S K x]),
    ("mul", [n, dr8 S K i, reduce S K x]), ("reduce", [n, a8 S K x i]), ("mul", [n, reduce S K (a8 S K x i), held S (product S K (i - 1))]), ("mul", [n, b8 S K x i, rest S K (7 - i)]),
    ("set", [s8 S K x i]), ("mul", [n, rest S K (7 - i), nonce S K i])]
/-- For the x-coordinates xs, after the checks ok and the conditions N -/
def signing (xs : List δ) (ok : δ) (N : Needs δ) : RTree δ :=
  let x (i : Nat) := xs.getD i (S.num 0)
  let ok := checks S K ok (eight.reverse.flatMap fun i => [item S K 0 i, reduce S K (x i), s8 S K (x i) i])
  let q := eight.flatMap fun i => [held S (reduce S K (x i)), held S (s8 S K (x i) i)]
  .ret ([("inverse", [S.num K.n, allNonces S K]), ("reduce", [S.num K.n, f S "add" [halfInverse S K, halfInverse S K]])] ++ stored S K ok q ++ N ++
      eight.flatMap fun i => signNeeds S K (x i) i) (f S "status" [ok] :: q.flatMap (bytes S K ok))
def signs8 : RTree δ :=
  let l := sums8 S K 1
  let u := unders S l false
  signing S K (xs8 S l (inverses S K u)) (guard8 S K 1 u.2) (needs8 S K 1 u.2)

/-- The first m bytes of digest i of eight, each of n bytes -/
def digestAt (n m i : Nat) : δ := f S "load" ((List.range m).map fun j => S.call "items" (n * i + j) [S.inp 0])
def digests8 (n : Nat) : RTree δ :=
  let d (i : Nat) := digestAt S n (min n K.size) i
  .ret (fine S ++ eight.flatMap fun i => [("reduce", [S.num K.n, d i]), ("set", [reduce S K (d i)])]) (f S "status" [all S] :: eight.map fun i => held S (reduce S K (d i)))

/-! Whole multiplications.  Inputs 16, 17 and 18 are the coordinates of the point. -/

/-- TIMES (point) or BASE; the results are Jacobian coordinates, or fractions over Z. -/
structure Whole where
  point : Bool
  jac : Bool

namespace Whole
variable (r : Whole)
def label : String := if r.point then "times" else "base"
def coordinate (args : List δ) (j : Nat) : δ := f S "reduce" [S.num K.p, S.call r.label j args]
def guard (ok : δ) (args : List δ) : δ := f S "check" [ok, r.coordinate S K args 2, S.num K.p]
def inverted (args : List δ) : String × List δ := ("inverse", [S.num K.p, r.coordinate S K args 2])
def divisor (args : List δ) : δ := if r.jac then S.get (S.mul (set S (r.coordinate S K args 2)) (set S (r.coordinate S K args 2))) else r.coordinate S K args 2
/-- With div the field has divisions. -/
def affine (div : Bool) (args : List δ) : δ × δ :=
  let c (j : Nat) := set S (r.coordinate S K args j)
  let v := set S (f S (r.inverted S K args).1 (r.inverted S K args).2)
  if r.jac then (S.get (S.mul (c 0) (S.mul v v)), S.get (S.mul (c 1) (S.mul v (S.mul v v)))) else (S.get (S.mul (c 0) v), S.get (S.mul (c 1) v))
def abscissa (div : Bool) (args : List δ) : δ := if div then f S "divide" [r.divisor S K args, r.coordinate S K args 0] else (r.affine S K div args).1
def needs (div : Bool) (args : List δ) : Needs δ :=
  (r.label, args) :: (List.range 3).map (fun j => ("reduce", [S.num K.p, S.call r.label j args])) ++ (List.range 3).map (fun j => ("set", [r.coordinate S K args j])) ++
    [r.inverted S K args, ("set", [f S (r.inverted S K args).1 (r.inverted S K args).2]), ("divide", [r.divisor S K args, r.coordinate S K args 0])]

def key (div : Bool) : RTree δ :=
  let d := load S K 0
  let args := [check S K (all S) d, d]
  let ok := r.guard S K (check S K (all S) d) args
  let q := r.affine S K div args
  .ret ([("status", [ok]), ("store", [ok, q.1, S.num K.size]), ("store", [ok, q.2, S.num K.size])] ++ opening S ++ r.needs S K div args) (f S "status" [ok] :: bytes S K ok q.1 ++ bytes S K ok q.2)

def shared (div : Bool) : RTree δ :=
  let d := load S K 0
  let args := [check S K (all S) d, d, S.get (S.mul (set S (S.inp 16)) (factor S).1), S.get (S.mul (set S (S.inp 17)) (factor S).2), f S "add" [S.inp 12, S.num 0]]
  let ok := r.guard S K (check S K (all S) d) args
  let x := r.abscissa S K div args
  .ret ([("status", [ok]), ("store", [ok, x, S.num K.size]), ("set", [S.inp 16]), ("set", [S.inp 17]), ("set", [S.inp 12])] ++ opening S ++ r.needs S K div args) (f S "status" [ok] :: bytes S K ok x)

def sign (div : Bool) : RTree δ :=
  let n := S.num K.n
  let d := load S K 0
  let k := load S K 1
  let dr := wmul S K (S.num K.rr) d
  let h := if div then wmul S K k (S.num K.half) else wmul S K (S.num K.half) k
  let args := [check S K (check S K (all S) d) k, k]
  let pair := [r.divisor S K args, r.coordinate S K args 0, f S "add" [h, S.num 0]]
  let x := if div then S.call "pair" 0 pair else r.abscissa S K div args
  let u := reduce S K x
  let a := f S "add" [wmul S K dr u, reduce S K (S.inp 12)]
  let w := if div then S.call "pair" 1 pair else f S "inverse" [n, h]
  let s := if div then wmul S K w (reduce S K a) else wmul S K (reduce S K a) w
  let ok := check S K (check S K (r.guard S K (check S K (check S K (all S) d) k) args) u) s
  .ret ([("mul", [n, S.num K.rr, d]), ("mul", if div then [n, k, S.num K.half] else [n, S.num K.half, k]), ("reduce", [n, x]), ("mul", [n, dr, u]), ("reduce", [n, S.inp 12]), ("reduce", [n, a]),
      if div then ("pair", pair) else ("inverse", [n, h]), ("mul", if div then [n, w, reduce S K a] else [n, reduce S K a, w]), ("status", [ok]), ("store", [ok, u, S.num K.size]), ("store", [ok, s, S.num K.size])] ++ opening S ++ r.needs S K div args)
    (f S "status" [ok] :: bytes S K ok u ++ bytes S K ok s)

end Whole

def onBase : Whole := ⟨false, !K.hom⟩
def onPoint : Whole := ⟨true, true⟩

/-- 4(y² − x³ + 3x − b), with 4b in input 13 -/
def away : α :=
  let x := set S (S.inp 16)
  let n := S.add (set S (S.inp 17)) (set S (S.inp 17))
  let t := S.mul (S.sub (S.mul x x) (S.add (S.add S.one S.one) S.one)) (S.add x x)
  S.sub (S.sub (S.sub (S.mul n n) (set S (S.inp 13))) t) t
def lies : δ := f S "check" [all S, f S "add" [S.get (away S), S.num 1], f S "add" [S.num 1, S.num 1]]
def liesNeeds : Needs δ := [("set", [S.inp 16]), ("set", [S.inp 17]), ("set", [S.inp 13])]

def pointCheck : RTree δ := .ret (("status", [lies S]) :: opening S ++ liesNeeds S) [f S "status" [lies S]]
def idle : RTree δ := .ret (fine S) [f S "status" [all S]]

/-- X, N, F² and F³ of what a routine gives; hom: as fractions over Z -/
def raisedBy (name : String) (hom : Bool) (args : List δ) : (α × α) × α × α :=
  let c (j : Nat) := set S (f S "reduce" [S.num K.p, S.call name j args])
  let zz := S.mul (c 2) (c 2)
  (if hom then (S.mul (c 0) (c 2), S.mul (S.add (c 1) (c 1)) zz) else (c 0, S.add (c 1) (c 1)), zz, S.mul zz (c 2))
def raisedNeeds (name : String) (args : List δ) : Needs δ :=
  (name, args) :: (List.range 3).flatMap fun j => [("reduce", [S.num K.p, S.call name j args]), ("set", [f S "reduce" [S.num K.p, S.call name j args]])]

def routineSum : RTree δ :=
  let twice (h : Nat) := reduce S K (f S "add" [S.inp h, S.inp h])
  let g := [all S, twice 12]
  let q := [all S, twice 11, S.inp 16, S.inp 17, S.inp 18]
  let r := raisedBy S K "base" K.hom g
  let z := raisedBy S K "times" false q
  let t := S.adds false [(S.raise z.1 r.2, S.raise r.1 z.2)] [S.raise z.2 r.2]
  let ok := f S "check" [all S, S.get (S.raise z.2 r.2).1, S.num K.p]
  .ret ([("reduce", [S.num K.n, f S "add" [S.inp 11, S.inp 11]]), ("reduce", [S.num K.n, f S "add" [S.inp 12, S.inp 12]]), ("status", [ok])] ++ raisedNeeds S K "base" g ++ raisedNeeds S K "times" q)
    [f S "status" [ok], S.get (head S t.2.1).1, S.get (head S t.1).1, S.get (head S t.2.1).1]

/-- The two multiples by the routines for public numbers, and their sum -/
def openPair : RTree δ :=
  let twice (h : Nat) := reduce S K (f S "add" [S.inp h, S.inp h])
  let g := [all S, twice 12]
  let q := [all S, twice 11, S.inp 16, S.inp 17, S.inp 18]
  let c (name : String) (args : List δ) := (List.range 3).map fun j => f S "reduce" [S.num K.p, S.call name j args]
  .ret ([("reduce", [S.num K.n, f S "add" [S.inp 11, S.inp 11]]), ("reduce", [S.num K.n, f S "add" [S.inp 12, S.inp 12]])] ++ fine S ++ raisedNeeds S K "open base" g ++ raisedNeeds S K "open times" q)
    (f S "status" [all S] :: c "open base" g ++ c "open times" q)
def jacobian (h : Nat) : (α × α) × α × α :=
  let c (j : Nat) := set S (S.inp (h + j))
  ((c 0, S.add (c 1) (c 1)), S.mul (c 2) (c 2), S.mul (S.mul (c 2) (c 2)) (c 2))
def openSum : RTree δ :=
  let r := jacobian S 44
  let z := jacobian S 16
  let t := S.adds false [(S.raise z.1 r.2, S.raise r.1 z.2)] [S.raise z.2 r.2]
  let ok := f S "check" [all S, S.get (S.raise z.2 r.2).1, S.num K.p]
  .ret (("status", [ok]) :: [44, 45, 46, 16, 17, 18].map fun h => ("set", [S.inp h])) [f S "status" [ok], S.get (head S t.2.1).1, S.get (head S t.1).1, S.get (head S t.2.1).1]

def timesKey : RTree δ :=
  let q := [all S, reduce S K (f S "add" [S.inp 11, S.inp 11]), S.inp 16, S.inp 17, S.inp 18]
  let z := raisedBy S K "times" false q
  .ret (("reduce", [S.num K.n, f S "add" [S.inp 11, S.inp 11]]) :: fine S ++ raisedNeeds S K "times" q) [f S "status" [all S], S.get z.1.1, S.get z.1.2, S.get z.2.1, S.get z.2.2]

/-! The runs of a batch.  Inputs: 20 to 23 the sum, 30 off, 31 met, from 100 on the bytes of the numbers in in0, pairs (x, y) from 1000 on (heads, or SUM) and from 2000 on (NEXT). -/
namespace Batch
def bytes' (h n : Nat) : δ := f S "load" ((List.range n).map (S.call "items" · [S.inp h]))
def done : δ := f S "status" [all S]
def pairs (h n : Nat) : List (α × α) := (List.range n).map fun j => pair S (h + 2 * j)
def next (a : δ) : δ := f S "add" [a, S.num 1]
def ranged : Nat → δ
  | 0 => all S
  | j + 1 => f S "check" [ranged j, next S (load S K (105 - j)), next S (S.num (if j < 2 then K.n else K.p))]
def range' : RTree δ := .ret [("status", [ranged S K 6])] [f S "status" [ranged S K 6], next S (load S K 100), next S (load S K 101)]

def weigh : RTree δ :=
  let n := S.num K.n
  let t := bytes' S 1 16
  let a := f S "add" [f S "add" [t, t], S.inp 13]
  let w := wmul S K (reduce S K a) (S.inp 14)
  let term (i : Nat) : Needs δ × δ :=
    let x := load S K (105 - i)
    let b := f S "add" [S.inp (11 + i), wmul S K x w]
    ([("mul", [n, x, w]), ("reduce", [n, b])], reduce S K b)
  .ret (fine S ++ ("reduce", [n, a]) :: ("mul", [n, reduce S K a, S.inp 14]) :: (term 0).1 ++ (term 1).1) [done S, (term 0).2, (term 1).2]

def inverting (z : α) : Needs δ := [("inverse", [S.num K.p, S.get z]), ("set", [inverse S K z])]
def opens : RTree δ := .ret (fine S ++ opening S) (done S :: coordinates S [(S.zero, S.one), (S.zero, S.one), (S.one, S.one)])
def closes : RTree δ := .ret (fine S) (done S :: coordinates S [pair S 30])

/-- off, met and the heads of g tables -/
def heads (g : Nat) : RTree δ :=
  let ts := S.twiceY ((List.range (7 * g)).map fun j => (set S (load S K (100 + 2 * j)), set S (load S K (100 + (2 * j + 1)))))
  let c := S.heads g ts
  .ret (fine S ++ ("set", [S.inp 13]) :: inverting S K c.2.2 ++ (List.range (14 * g)).map fun j => ("set", [load S K (100 + j)]))
    (done S :: coordinates S ((S.offAll g (set S (S.inp 13)) (pair S 30).1 ts, S.mul (pair S 30).2 c.2.2) :: S.affine c (set S (inverse S K c.2.2))))

/-- met and the sums -/
def sums (ps : List ((α × α) × (α × α))) : RTree δ :=
  let z := (S.ends 8 (S.gaps ps)).2
  .ret (fine S ++ inverting S K z) (done S :: S.get (S.mul (S.cast (S.inp 31)) z) :: coordinates S (S.row 8 ps (set S (inverse S K z))))
def entries (g first n : Nat) : RTree δ := sums S K (S.halves g first n (pairs S 1000 (12 * g)))
def row (n : Nat) : RTree δ := sums S K ((pairs S 1000 n).zip (pairs S 2000 n))
def join (n : Nat) : RTree δ :=
  let r := S.chainUp true (pair S 20) (pair S 22) (S.twiceY (pairs S 1000 n))
  .ret (fine S) (done S :: coordinates S [r.1, r.2])
def signs (n : Nat) : RTree δ :=
  let piece (h c : Nat) := (List.range c).map (S.call "digits" · [S.num c, S.num 0, S.num 6, S.inp h])
  .ret (fine S) (done S :: piece 10 48 ++ piece 11 (n - 48))
def stow : RTree δ :=
  let a := f S "add" [S.inp 10, S.inp 11]
  .ret (fine S ++ [("store", [all S, a, S.num K.size])]) (done S :: bytes S K (all S) a)

/-- 0 RANGE, 1 WEIGH, 2 OPEN, 3 HEADS, 4 to 6 TABLES, 7 PIECES, 8 ROW, 9 JOIN, 10 CLOSE, 11 SIGNS -/
def tree (i : Nat) : RTree δ :=
  let (g, k) := (K.bits / 128, stripOf K.bits)
  match i with
  | 0 => range' S K | 1 => weigh S K | 2 => opens S | 3 => heads S K g | 7 => signs S k | 8 => row S K k | 9 => join S k | 10 => closes S | 11 => stow S K
  | _ => entries S K g (k * (i - 4)) (min k (64 * g - k * (i - 4)))
end Batch

/-- The programs, by the numbers of cNumber. -/
def program : Nat → RTree δ
  | 0 => if K.base then (onBase K).key S K K.hom else times S K 1 true | 1 => if K.times then onPoint.shared S K K.hom else if K.method = 0 then times S K 2 false else byMethod S K
  | 2 => if K.base then (onBase K).sign S K K.hom else sign S K | 3 => scalars S K | 4 => prepared S K | 5 => preparedSum S K
  | 6 => onceKey S K | 7 => onceG S K | 9 => curveTest S K | 10 => onceComb S K | 11 => onceDigits S K | 12 => times S K 3 false
  | 13 => bothDigits S K | 14 => bothSum S K | 15 => if K.opens then openSum S K else if K.sums && K.times then routineSum S K else idle S | 16 => if K.times || K.opens then pointCheck S else idle S
  | 17 => if K.method = 0 then idle S else windowTables S K | 18 => if K.opens then openPair S K else if K.times then timesKey S K else idle S | 20 => times S K 2 true
  | 21 => keys8 S K | 22 => signs8 S K | 98 => digests8 S K K.stride
  | 38 => Lift.tree S K.size K.bits K.halfY 1 | 39 => Lift.tree S K.size K.bits K.halfY 4 | 44 => Lift.tree S K.size K.bits K.halfY 8 | 45 => Lift.tree S K.size K.bits K.halfY 16
  | 50 => Batch.tree S K 0 | 51 => Batch.tree S K 1 | 52 => Batch.tree S K 2 | 53 => Batch.tree S K 3 | 54 => Batch.tree S K 4 | 55 => Batch.tree S K 5 | 56 => Batch.tree S K 6 | 57 => Batch.tree S K 7 | 58 => Batch.tree S K 8 | 59 => Batch.tree S K 9 | 60 => Batch.tree S K 10 | 61 => Batch.tree S K 11
  | 23 => bases S | 24 => halves S K | 25 => halvesSum S K | 26 => equal S | 46 => onceAll S K | 8 => compare S | 97 => curveTest S K
  | i => if 27 ≤ i ∧ i < 38 then piece S K (pieceOf i).1 (pieceOf i).2 else compare S
end Expect

def noNeed (f : String) : Bool := ["id", "load", "check", "add", "digits", "windows", "sign", "below", "apart", "zero", "shift", "table", "mark", "sub", "odd", "up", "short"].contains f
def rawBase : Nat := 1000000

/-- The function on words gives what program i is expected to give. -/
def Dump.accepts (D : Dump) (i : Nat) (le : Nat → Nat → Bool) (means : Nat → List Lane) (f : Isa.Fn) (apart : Bool := false) : Bool :=
  netCheck le means rawBase (D.run i).given f (D.run i).want noNeed (Expect.program · (D.consts apart) i)

/-- The strings of eight scalars that run i reads -/
def inRows (i : Nat) : List Nat := if i = 21 then [0] else if i = 22 then [0, 1] else []
def Dump.spurns (D : Dump) (i : Nat) (le : Nat → Nat → Bool) (means : Nat → List Lane) (f : Isa.Fn) : Bool :=
  (inRows i).isEmpty || refuseAll le means rawBase (D.run i).given f (D.run i).want ((inRows i).flatMap fun h => Expect.eight.map fun j => (loadedAt h D.form.size j, .num (D.constant 4)))

/-- And it refuses scalars out of range: with status 1, and in the secret programs with zeros. -/
def Dump.judged (D : Dump) (i : Nat) (le : Nat → Nat → Bool) (means : Nat → List Lane) (f : Isa.Fn) (apart : Bool := false) : Bool :=
  (D.accepts i le means f apart && D.spurns i le means f) && (if i < 2 ∨ i = 12 ∨ i = 20 then [0] else if i < 4 then [0, 1] else []).all fun h =>
    refuseCheck le means rawBase (D.run i).given f (if i = 3 then [.data 0 [0]] else (D.run i).want) (loaded h D.form.size, .num (D.constant 4))

def Dump.tapeOk (D : Dump) (i : Nat) : Bool :=
  let t := tapeFn D.form (D.run i)
  let end' := (Tape.start (D.run i)).run D.form (D.run i) (.c 0) (D.run i).prog
  D.judged i (· ≤ ·) (t.2.getD · []) t.1 && ((D.run i).secret && (D.run i).keeps.isEmpty || ((D.run i).keeps ++ (D.run i).consts.map (·.1)).all (!end'.dirty.getD · true))

def Dump.writerOk (D : Dump) (i : Nat) : Bool :=
  let t := writerFn D i
  netCheck (· ≤ ·) (t.2.1.getD · []) rawBase D.writer.given t.1 t.2.2 noNeed (Expect.writer · D.consts i) && D.places' i == Expect.places (D.comb i).shape (i == 2)

end NistP.Small
