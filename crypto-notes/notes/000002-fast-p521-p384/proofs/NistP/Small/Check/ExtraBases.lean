import NistP.Small.Check.Api
/-!
# The calls on combs of several points (not trusted: Small/Extra/Bases.lean)

Inputs as in Check/Api; multiple j > 0 of verify_multiples is in 60 + 2j and 61 + 2j.
-/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace
namespace Expect
variable {α δ : Type} (S : Sig α δ) (K : Consts)

def after (n : Needs δ) : RTree δ → RTree δ
  | .ret m v => .ret (n ++ m) v | .fork m a b d => .fork (n ++ m) a b d | .more => .more

/-- enter; go gets what ON_CURVE gives. -/
def entering (x y : δ) (bad : RTree δ) (go : List δ → RTree δ) : RTree δ :=
  let t := curveTest (with' S [(10, x), (11, y), (13, S.num K.b)]) K
  .fork [] (f S "below" [x, S.num K.p]) (.fork [] (f S "below" [y, S.num K.p]) (.fork (needs t) (isZero S (nth S (vals t) 1)) (go (vals t)) bad) bad) bad

/-- The loop of bases from point j on; go gets the states of the teeth and of the start. -/
def sharing (count : Nat) (bad : RTree δ) (go : List δ → List δ → RTree δ) : Nat → List (δ × δ) → List δ → List δ → RTree δ
  | _, [], teeth, start => go teeth start
  | j, x :: l, teeth, start => entering S K x.1 x.2 bad fun v =>
    let p := piece (with' S ((List.range 4).map fun i => (40 + i, kept S v (4 + i)))) K count j
    after (needs p) (sharing count bad go (j + 1) l (teeth ++ (vals p).tail.take (4 * (6 / count))) (if j = 0 then (vals p).tail.drop (4 * (6 / count)) else start))

/-- bases; go gets the tables and their scale. -/
def basesOf (pts : List (δ × δ)) (bad : RTree δ) (go : List (Nat × δ) → RTree δ) : RTree δ :=
  sharing S K pts.length bad (fun teeth start =>
    let c := bases (with' S ((12, S.num (2 ^ 256)) :: (List.range 28).map fun h => (40 + h, if h < 24 then kept S teeth (4 * sixOrder.getD (h / 4) 0 + h % 4) else kept S start (h % 4))))
    let table (h : Nat) := f S "table" ((List.range 32).map fun e => nth S (vals c) (1 + (2 * sixPlaces.idxOf e + h)))
    after (needs c) (go [(26, kept S (vals c) 65), (27, kept S (vals c) 66), (24, kept S (vals c) 67), (25, kept S (vals c) 68), (100, table 0), (101, table 1)])) 0 pts [] []

/-- HALVES, pick and HALVES_SUM for g in T2 and u in T1: the conditions and the values -/
def halfSum (tables : List (Nat × δ)) (g u : δ) : Needs δ × List δ :=
  let d := halves (with' S [(12, g)]) K
  let m := (K.shape 0).count * (K.shape 0).columns
  let s := halvesSum (with' S ((11, u) :: tables) (picking S K (vals d).tail m)) K
  (needs d ++ pickNeeds S K (vals d).tail m ++ needs s, vals s)

/-- What a comb by windows lacks in its offset -/
def begun : Nat := if K.windows = 0 then 0 else 2 ^ across K

def verifyMultiples (count n : Nat) : RTree δ :=
  basesOf S K ((List.range count).map fun j => if j = 0 then (load S K 3, load S K 4) else (load S K (60 + 2 * j), load S K (61 + 2 * j))) (status S 1) fun tables =>
    scalars' S K n fun N r u2 u1 =>
      let s := halfSum S K tables u1 (f S "add" [u2, S.num (K.offset 2 - begun K)])
      .fork (N ++ s.1) (isZero S (nth S s.2 1)) (verify S K n) (comparing S K [] r (kept S s.2 2) (kept S s.2 4))

end Expect
end NistP.Small
