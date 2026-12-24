import NistP.Small.Check.Api
/-!
# The further functions of fastp.h on secrets, and check_point (not trusted: Small/Extra/Api.lean)

Inputs as in Check/Api; in the calls on eight, 0, 1 and 2 hold eight strings in a row.
-/
namespace NistP.Small.Extra
open NistP.SmallBase NistP.SmallBase.Trace Expect
variable {α δ : Type} (S : Sig α δ) (K : Consts)

/-- The longest digests that sign8 takes -/
def longest (_bits : Nat) : Nat := 65
def outBytes (size a n : Nat) : Nat := if a = 6 then 2 * size else if a = 7 then 0 else if a = 10 then 2 * size * n else 16 * size
def zeros (n : Nat) : RTree δ := .ret [] (S.num 1 :: .replicate n (S.num 0))

def checkPoint : RTree δ :=
  let x := load S K 3
  let y := load S K 4
  let t := curveTest (with' S [(10, x), (11, y), (13, S.num K.b)]) K
  .fork [] (f S "below" [x, S.num K.p]) (.fork [] (f S "below" [y, S.num K.p]) (.fork (needs t) (isZero S (nth S (vals t) 1)) (status S 0) (status S 1)) (status S 1)) (status S 1)

def sign8 (n : Nat) : RTree δ :=
  let d := digests8 (with' S [(0, S.inp 2)]) K n
  let t := signs8 (with' S (eight.map fun i => (50 + i, kept S (vals d) (1 + i)))) K
  .ret (needs d ++ needs t) (vals t)

/-- Multiple j of n is by 2 to this power. -/
def place (bits n j : Nat) : Nat := j * (6 / n) * ((bits + 5) / 6)
def power (k : Nat) : δ := f S "table" ((List.range K.size).map fun j => S.num (2 ^ k / 256 ^ (K.size - 1 - j) % 256))
def multiples (n : Nat) : List Nat → List δ → RTree δ
  | [], out => .ret [] (S.num 0 :: out)
  | j :: l, out => point S K false (zeros S (2 * K.size * n)) fun tables =>
    let t := times (with' S ((0, power S K (place K.bits n j)) :: tables)) K 2 true
    .fork (needs t) (nth S (vals t) 0) (zeros S (2 * K.size * n)) (multiples n l (out ++ (vals t).tail))

/-- 6 multiply, 7 check_point, 8 public_keys8, 9 sign8 (digests of n bytes), 10 multiples (n of them).  With early, the run on secrets is left out. -/
def api (a n : Nat) (early : Bool := false) : RTree δ :=
  match a with
  | 6 => point S K true (zeros S (2 * K.size)) fun tables => if early then .ret [] [] else times (with' S tables) K 2 true
  | 7 => checkPoint S K
  | 8 => if early then .ret [] [] else keys8 S K
  | 9 => if longest K.bits < n then zeros S (16 * K.size) else if early then .ret (needs (digests8 (with' S [(0, S.inp 2)]) K n)) [] else sign8 S K n
  | _ => multiples S K n (List.range' 1 (n - 1)) ([3, 4].flatMap fun h => (List.range K.size).map (S.call "items" · [S.inp h]))

end NistP.Small.Extra
