import NistP.Small.Check.ExtraApart
import NistP.Small.Check.ExtraBases
/-!
# check_claim (not trusted: Small/Extra/ClaimReal.lean)

Inputs: A in 3 and 4, R in 62 and 63, s in 5, h in 6.  gen has the coordinates of G.
-/
namespace NistP.Small.Expect
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ : Type} (S : Sig α δ) (K : Consts) (gen : Nat × Nat)

def halfSize (a r : δ × δ) (k1 k2 : δ) (off same different unknown : RTree δ) : RTree δ :=
  basesOf S K [a, r] off fun tables => shortened S K k1 k2 unknown fun N g t i =>
    let s := halfSum S K tables g t
    let q := if i = 2 then (S.num gen.1, S.num gen.2) else if i = 0 then a else r
    equalTo S (N ++ s.1) q.1 q.2 s.2 2 same different unknown

/-- pointAt for constants, of which the checks would multiply out all powers: they lose sight of the coordinates. -/
def unseen (v : List δ) (j : Nat) : δ := if j < 6 then f S "table" [nth S v j] else kept S v j
def generator (x y : δ) (go : List (Nat × δ) → RTree δ) : RTree δ :=
  let t := curveTest (with' S [(10, x), (11, y), (13, S.num K.b)]) K
  let c := onceComb (with' S ((12, seeded S false) :: (List.range 4).map fun j => (40 + j, unseen S (vals t) (4 + j)))) K
  let table (h : Nat) := f S "table" ((List.range 32).map fun e => nth S (vals c) (1 + (2 * sixPlaces.idxOf e + h)))
  .fork [] (f S "below" [x, S.num K.p]) (.fork [] (f S "below" [y, S.num K.p]) (.fork (needs t) (isZero S (nth S (vals t) 1))
    (after (needs c) (go [(26, kept S (vals c) 65), (27, kept S (vals c) 66), (24, kept S (vals c) 67), (25, kept S (vals c) 68), (100, table 0), (101, table 1)])) .more) .more) .more

def checkClaim : RTree δ :=
  let a := (load S K 3, load S K 4)
  let r := (load S K 62, load S K 63)
  let s := load S K 5
  let h := load S K 6
  let k1 := halve S K s
  let k2 := opposite S K (halve S K h)
  let last (u2 u1 : δ) (tables) := RTree.fork [] (isZero S u2) (status S 1) <|
    apartTo S K tables u2 u1 fun n v j => equalTo S n r.1 r.2 v j (status S 0) (status S 1) (status S 1)
  .fork [] (below S s K.n) (.fork [("mul", [S.num K.n, s, S.num K.half])] (below S h K.n) (after [("mul", [S.num K.n, h, S.num K.half]), turning S K (halve S K h)] <|
    halfSize S K gen a r k1 k2 (status S 1) (status S 0) (status S 1) (.fork [] (isZero S k2) (generator S K (S.num gen.1) (S.num gen.2) (last k1 k2)) (pointAt S K a.1 a.2 false .more (last k2 k1)))) (status S 1)) (status S 1)

end NistP.Small.Expect
