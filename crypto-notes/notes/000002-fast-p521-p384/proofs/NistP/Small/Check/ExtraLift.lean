import NistP.SmallBase.Check.TraceSym
import NistP.SmallBase.Check.Rows
/-! # LIFT in public.h: points from their compressed form (not trusted: Small/Extra/Lift.lean) -/
namespace NistP.SmallBase.Ops
variable {α : Type} (A : Ops α)

/-- a^(2^k) -/
def squared : Nat → α → α
  | 0, a => a
  | k + 1, a => squared k (A.mul a a)
def squares (a : α) (k : Nat) (b : α) : α := A.mul (A.squared k a) b

/-- 4·(x³ − 3x) + b -/
def cubic (b x : α) : α :=
  let y := A.mul (A.sub (A.mul x x) (A.triple A.one)) x
  A.add (A.dbl (A.dbl y)) b

def root (bits : Nat) (a : α) : α :=
  if bits = 521 then A.squared 519 a else
  let x2 := A.squares a 1 a
  let x3 := A.squares x2 1 a
  let x15 := A.squares (A.squares (A.squares x3 3 x3) 6 (A.squares x3 3 x3)) 3 x3
  let x30 := A.squares x15 15 x15
  let x60 := A.squares x30 30 x30
  let x120 := A.squares x60 60 x60
  A.squared 30 (A.squares (A.squares (A.squares (A.squares x120 120 x120) 15 x15) 33 (A.squares x30 2 x2)) 64 a)

/-- all_zero: sums of squares, by halves -/
def allZero : Nat → List α → α
  | 0, v => v.headD A.zero
  | f + 1, v =>
    let n := v.length
    if n ≤ 1 then v.headD A.zero else
      allZero f (List.zipWith (fun a b => A.add (A.mul a a) (A.mul b b)) (v.take (n / 2)) (v.drop (n - n / 2)) ++ (v.take (n - n / 2)).drop (n / 2))

/-- What is zero if all roots exist, and these over two -/
def lifted (bits : Nat) (b half : α) (xs : List α) : α × List α :=
  let r := xs.map fun x => let a := A.cubic b x; (a, A.root bits a)
  (A.allZero xs.length (r.map fun p => A.sub (A.mul p.2 p.2) p.1), r.map fun p => A.mul p.2 half)

/-- y with the parity of the tag t, where r is y/2 less (p + 1)/2 if it can be -/
def signed (half five y r t : α) : α :=
  A.mul (A.mul y (A.sub A.one (A.dbl (A.dbl (A.sub (A.mul y half) r))))) (A.sub five (A.dbl t))
end NistP.SmallBase.Ops

namespace NistP.Small.Lift
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ : Type} (S : Sig α δ) (size bits half : Nat) (b4 : δ) (byte : Nat → Nat → δ)

def f (name : String) (l : List δ) : δ := S.call name 0 l
def set (d : δ) : α := S.cast (f S "set" [d])
/-- The bytes of point i: a tag, then x. -/
def tag (i : Nat) : δ := f S "load" [byte i 0]
def abscissa (i : Nat) : δ := f S "load" ((List.range' 1 size).map (byte i))
def two : δ := f S "add" [S.num 1, S.num 1]
def four : δ := f S "add" [two S, two S]
def five : δ := f S "add" [four S, S.num 1]
def tags : Nat → δ
  | 0 => S.num (2 ^ 64 - 1)
  | i + 1 => f S "check" [f S "check" [tags i, S.num 1, tag S byte i], tag S byte i, four S]
def found (n : Nat) : α × List α := S.lifted bits (set S (b4)) (set S (S.num half)) ((List.range n).map fun i => set S (abscissa S size byte i))
def halved (y : α) : List δ := [S.num half, S.get (S.mul y (set S (S.num half)))]
def ordinate (y : α) (i : Nat) : δ := S.get (S.signed (set S (S.num half)) (set S (five S)) y (set S (f S "reduce" (halved S half y))) (set S (tag S byte i)))
/-- x, as it is kept until the output is written -/
def again (i : Nat) : δ := S.get (set S (abscissa S size byte i))
def bytes (ok a : δ) : List δ := (List.range size).map (S.call "store" · [ok, a, S.num size])

/-- n points; b4 is four times the b of the curve. -/
def treeOn (n : Nat) : RTree δ :=
  let r := found S size bits half b4 byte n
  let ok := f S "check" [tags S byte n, f S "add" [S.get r.1, S.num 1], two S]
  .ret ([("set", [S.num 0]), ("set", [S.num 1]), ("set", [b4]), ("set", [S.num half]), ("set", [five S]), ("status", [ok])] ++
      r.2.zipIdx.flatMap fun (y, i) => [("set", [abscissa S size byte i]), ("set", [tag S byte i]), ("reduce", halved S half y), ("set", [f S "reduce" (halved S half y)]),
        ("store", [ok, again S size byte i, S.num size]), ("store", [ok, ordinate S half byte y i, S.num size])])
    (f S "status" [ok] :: r.2.zipIdx.flatMap fun (y, i) => bytes S size ok (again S size byte i) ++ bytes S size ok (ordinate S half byte y i))
/-- The run: 4b is input 13, and point i input 60 + i. -/
def tree (n : Nat) : RTree δ := treeOn S size bits half (S.inp 13) (fun i j => S.call "items" j [S.inp (60 + i)]) n
end NistP.Small.Lift
