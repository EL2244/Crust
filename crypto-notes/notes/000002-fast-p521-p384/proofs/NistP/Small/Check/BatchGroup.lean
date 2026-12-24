import NistP.Small.Check.Api
/-!
# fastp_group: runs and glue (Case and numbers are part of the statements; the trees are not trusted: Small/Extra/Group.lean)

Inputs: 2000 + 6i + q number q of claim i, 3000 + i its random bytes, 4000 + 6v + q number q of spare claim v, 30 and 31 the start of G's comb.
-/
namespace NistP.Small.Expect.Batch
open NistP.SmallBase NistP.SmallBase.Trace

/-- The number of each claim's key; keys count from 1, in the order in which they first occur. -/
structure Case where
  key : List Nat
  deriving Repr, Inhabited

def side (K : Consts) : Nat := K.bits / 128
/-- The columns of a band -/
def strip (K : Consts) : Nat := stripOf K.bits
def goal (K : Consts) : Nat := ((K.n + 1) / 2 + (K.n - 2 ^ (8 * K.size) % K.n)) % K.n
def shift (K : Consts) : Nat := (2 ^ (8 * K.size) - K.n) / 2
def weight0 (K : Consts) : Nat := K.n + 1 - 2 ^ (2 * strip K)
def weight1 (K : Consts) : Nat := K.rr * ((K.n + 1) / 2) % K.n
/-- end, offset, weigh[0] and weigh[1] in extra -/
def numbers (K : Consts) : List Nat := [goal K, shift K, weight0 K, weight1 K]

namespace Case
def one (n : Nat) : Case := ⟨.replicate n 1⟩
def own (n : Nat) : Case := ⟨List.range' 1 n⟩
variable (c : Case)
def count : Nat := c.key.length
def keyOf (i : Nat) : Nat := c.key.getD i 0
def keys : Nat := c.key.foldl max 0 + 1
def rows : Nat := (c.keys + 6) / 7
def all : Nat := c.rows + (c.count + 6) / 7
/-- The input with number q of claim i; equal keys are the same inputs. -/
def source (i q : Nat) : Nat := if i < c.count then 2000 + 6 * (if q < 2 then c.key.idxOf (c.keyOf i) else i) + q else 4000 + 6 * (i % 7 + 1) + q
def random (i : Nat) : Nat := if i < c.count then 3000 + i else 4005
/-- The input with x of tooth q; y follows. -/
def tooth (q : Nat) : Nat := if 7 * c.rows ≤ q then c.source (q - 7 * c.rows) 2 else if q = 0 then 4002 else if q < c.keys then 2000 + 6 * c.key.idxOf q else 4002 + 6 * (q % 7 + 1)
end Case

variable {α δ : Type} (S : Sig α δ) (K : Consts) (c : Case)

/-- Run i on these inputs; those from 100, 1000 and 2000 on are a, p and q. -/
def call (i : Nat) (l : List (Nat × δ)) (a p q : Nat → δ := fun _ => S.num 0) : RTree δ :=
  tree (with' S l fun h => if h < 1000 then a (h - 100) else if h < 2000 then p (h - 1000) else q (h - 2000)) K i

def ranging (i : Nat) : RTree δ := call S K 0 [] fun q => S.inp (c.source i q)
/-- The tests of the claims from i on, n of them; where the runs are read whole, a key is seen to equal itself. -/
def sorted (go : RTree δ) : Nat → Nat → RTree δ
  | _, 0 => go
  | i, n + 1 => .fork (needs (ranging S K c i)) (nth S (vals (ranging S K c i)) 0) (status S 1) <|
    let apart (j : Nat) := let (a, b) := (vals (ranging S K c (c.key.idxOf j)), vals (ranging S K c i)); f S "apart" [nth S a 1, nth S b 1, nth S a 2, nth S b 2]
    (List.range' 1 (c.keyOf i - 1)).foldr (fun j t => .fork [] (apart j) t .more) <|
      if c.key.idxOf (c.keyOf i) = i ∨ K.apart then sorted go (i + 1) n else .fork [] (apart (c.keyOf i)) .more (sorted go (i + 1) n)

/-- Conditions, the halves of the scalars, and T2 -/
abbrev Sums (δ : Type) := Needs δ × List δ × δ
def weighClaim (s : Sums δ) (i : Nat) : Sums δ :=
  let t := call S K 1 [(1, S.inp (c.random i)), (11, nth S s.2.1 (c.keyOf i)), (12, s.2.2), (13, S.num (weight0 K)), (14, S.num (weight1 K))] fun q => S.inp (c.source i q)
  (s.1 ++ needs t, s.2.1.set (c.keyOf i) (nth S (vals t) 1), nth S (vals t) 2)
def halves : Needs δ × List δ :=
  let s := (List.range (7 * (c.all - c.rows))).foldl (weighClaim S K c) ([], .replicate c.keys (S.num 0), S.num 0)
  let a := f S "add" [f S "sub" [S.num K.n, s.2.2], S.num (goal K)]
  (s.1 ++ [("reduce", [S.num K.n, a])], s.2.1.set 0 (reduce S K a))

/-- The runs that make the signs of the keys -/
def stowed (h : List δ) : List (RTree δ) := (List.range (7 * c.rows)).map fun j => call S K 11 [(10, nth S h j), (11, S.num (shift K))]
/-- Byte b, from the lowest, of the signs of tooth q -/
def signByte (l : List (RTree δ)) (q b : Nat) : δ :=
  if q < 7 * c.rows then nth S (vals (l.getD q .more)) (K.size - b)
  else if q - 7 * c.rows < c.count ∧ b < 16 then S.call "items" (15 - b) [S.inp (3000 + (q - 7 * c.rows))] else S.num 0

/-- Conditions, off, met, and the entries so far, as x and y -/
abbrev Made (δ : Type) := Needs δ × δ × δ × List δ
def makeStrip (hs : List δ) (s : Made δ) (j : Nat) : Made δ :=
  let t := call S K (4 + j) [(31, s.2.2.1)] (p := fun e => kept S hs (3 + e))
  (s.1 ++ needs t, s.2.1, kept S (vals t) 1, s.2.2.2 ++ (vals t).drop 2)
def makeTables (s : Made δ) (b : Nat) : Made δ :=
  let t := call S K 3 [(13, S.num K.b), (30, s.2.1), (31, s.2.2.1)] fun j => S.inp (c.tooth (7 * side K * b + j / 2) + j % 2)
  (List.range ((64 * min (side K) (c.all - side K * b) + strip K - 1) / strip K)).foldl (makeStrip S K (vals t)) (s.1 ++ needs t, kept S (vals t) 1, kept S (vals t) 2, s.2.2.2)
def tabled : Made δ :=
  let t := call S K 2 []
  (List.range ((c.all + side K - 1) / side K)).foldl (makeTables S K c) (needs t, kept S (vals t) 3, kept S (vals t) 4, [])
/-- The halves of all tables -/
def halved (l : List δ) : List (δ × δ) := (List.range c.all).map fun t =>
  let half (h : Nat) := f S "table" ((List.range 64).map fun e => nth S l (128 * t + 2 * e + h))
  (half 0, half 1)

/-- Row r in the strip from byte low on: the conditions, and x and y of each column -/
def picked (l : List (RTree δ)) (ts : List (δ × δ)) (low r : Nat) : Needs δ × List δ :=
  let k := strip K
  let piece (first n : Nat) := f S "load" ((List.range (7 * n)).map fun x => signByte S K c l (7 * r + (6 - x / n)) (first + n - 1 - x % n))
  let d := call S K 7 [(10, piece low 6), (11, piece (low + 6) (k / 8 - 6))]
  let t := ts.getD r (S.num 0, S.num 0)
  let T := with' S [(100, t.1), (101, t.2)]
  let one (j : Nat) : Needs δ × List δ :=
    let e := nth S (vals d) (1 + j)
    ([("scan.x", [t.1, e]), (if K.apart then "scan.x" else "scan.n", [t.2, e])], [fetched T K 100 e false, fetched T K 100 e true])
  (needs d ++ (List.range k).flatMap fun j => (one j).1, (List.range k).flatMap fun j => (one j).2)

/-- Conditions, met, and a list: the columns of a strip, or the sum -/
abbrev Added (δ : Type) := Needs δ × δ × List δ
def addRow (l : List (RTree δ)) (ts : List (δ × δ)) (low : Nat) (s : Added δ) (r : Nat) : Added δ :=
  let p := picked S K c l ts low (r + 1)
  let t := call S K 8 [(31, s.2.1)] (p := nth S s.2.2) (q := nth S p.2)
  (s.1 ++ p.1 ++ needs t, kept S (vals t) 1, (List.range (2 * strip K)).map fun e => kept S (vals t) (2 + e))
/-- Strip number n − 1 − i of n -/
def addStrip (l : List (RTree δ)) (ts : List (δ × δ)) (s : Added δ) (i : Nat) : Added δ :=
  let low := K.size - strip K / 8 * (i + 1)
  let p := picked S K c l ts low 0
  let u := (List.range ((if low < strip K / 4 then c.all else c.rows) - 1)).foldl (addRow S K c l ts low) (s.1 ++ p.1, s.2.1, p.2)
  let t := call S K 9 ((List.range 4).map fun j => (20 + j, nth S s.2.2 j)) (p := nth S u.2.2)
  (u.1 ++ needs t, u.2.1, (List.range 4).map fun j => kept S (vals t) (1 + j))

/-- 0 SAME, 1 DIFFERENT, 2 UNKNOWN; (x, y) is G. -/
def group (x y : Nat) : RTree δ :=
  sorted S K c (
    let h := halves S K c
    let l := stowed S K c h.2
    let m := tabled S K c
    let o := vals (call S K 2 [])
    let s := (List.range (8 * K.size / strip K)).foldl (addStrip S K c l (halved S c m.2.2.2)) ([], m.2.2.1, [S.inp 30, S.inp 31, kept S o 5, kept S o 6])
    let z := call S K 10 [(30, m.2.1), (31, s.2.1)]
    let e := equal (with' S ((10, S.num x) :: (11, S.num y) :: (List.range 4).map fun j => (20 + j, nth S s.2.2 j)))
    .fork (h.1 ++ l.flatMap needs ++ m.1 ++ s.1 ++ needs z) (isZero S (nth S (vals z) 1))
      (.fork [] (isZero S (nth S (vals z) 2)) (status S 2) (.fork (needs e) (isZero S (nth S (vals e) 2)) (status S 2) (.fork [] (isZero S (nth S (vals e) 1)) (status S 0) (status S 1))))
      (status S 1)) 0 c.count

end NistP.Small.Expect.Batch
