import NistP.Small.Check.Expect
/-!
# The functions of fastp.h: programs and glue, with a fork for each test of the glue (not trusted: Small/Api.lean)

Inputs: 0 d, 1 k, 2 the digest, 3 x, 4 y, 5 r (in ECDH its first 32 bytes are the seed), 6 s, 7 a byte that is not zero if a key or peer is valid for this field; halves of tables from 100 (secret; G's, or the peer's), 300 (G, public), 400 (the key).
-/
namespace NistP.Small
open NistP.SmallBase NistP.SmallBase.Trace

namespace Expect
variable {α δ : Type} (S : Sig α δ) (K : Consts)

def with' (l : List (Nat × δ)) (rest : Nat → δ := S.inp) : Sig α δ := { S with inp := fun h => (l.lookup h).getD (rest h) }
def cap : Sig α δ := { S with inp := fun h => if h < rawBase then S.inp h else S.num 0 }
/-- Data that remember the residue from which they were made, so that it passes from run to run as it is. -/
def lift : Sig α (δ × Option α) :=
  { S.toOps with
    cast := fun d => d.2.getD (S.cast d.1), get := fun a => (S.get a, some a), num := fun n => (S.num n, none), inp := fun h => (S.inp h, none)
    call := fun f j l => (S.call f j (l.map (·.1)), if f = "set" ∧ j = 0 ∧ l.length = 1 then l.head?.bind (·.2) else none) }
def lower : RTree (δ × Option α) → RTree δ
  | .ret n v => .ret (n.map fun x => (x.1, x.2.map (·.1))) (v.map (·.1))
  | _ => .more
def vals : RTree δ → List δ | .ret _ v => v | _ => []
def needs : RTree δ → Needs δ | .ret n _ => n | _ => []
def nth (v : List δ) (j : Nat) : δ := v.getD j (S.num 0)
/-- A residue handed on to a later run -/
def kept (v : List δ) (j : Nat) : δ := f S "set" [nth S v j]
def isZero (a : δ) : δ := f S "zero" [a]
def status (n : Nat) : RTree δ := .ret [] [S.num n]

def digest (n : Nat) : δ :=
  let e := f S "load" ((List.range n).map (S.call "items" · [S.inp 2]))
  if K.bits < 8 * n then f S "shift" [e, S.num (8 * n - K.bits)] else e

/-- The random scale: 2^256 plus the seed, if any. -/
def seeded (on : Bool) : δ := if on then f S "mark" [f S "load" ((List.range 32).map (S.call "items" · [S.inp 5]))] else S.num (2 ^ 256)

/-- comb_of_bytes for a point seen once; go gets the tables and their scale. -/
def pointAt (x y : δ) (on : Bool) (bad : RTree δ) (go : List (Nat × δ) → RTree δ) : RTree δ :=
  let t := curveTest (with' S [(10, x), (11, y), (13, S.num K.b)]) K
  let c := onceComb (with' S ((12, seeded S on) :: (List.range 4).map fun j => (40 + j, kept S (vals t) (4 + j)))) K
  let table (h : Nat) := f S "table" ((List.range 32).map fun e => nth S (vals c) (1 + (2 * sixPlaces.idxOf e + h)))
  .fork [] (f S "below" [x, S.num K.p]) (.fork [] (f S "below" [y, S.num K.p]) (.fork (needs t) (isZero S (nth S (vals t) 1))
    (match go [(26, kept S (vals c) 65), (27, kept S (vals c) 66), (24, kept S (vals c) 67), (25, kept S (vals c) 68), (100, table 0), (101, table 1)] with
      | .ret n v => .ret (needs c ++ n) v | .fork n a b d => .fork (needs c ++ n) a b d | .more => .more) bad) bad) bad
def point := pointAt S K (load S K 3) (load S K 4)

/-- The same with the tables of a method -/
def windowPoint (bad : RTree δ) (go : List (Nat × δ) → RTree δ) : RTree δ :=
  let x := load S K 3
  let y := load S K 4
  let t := curveTest (with' S [(10, x), (11, y), (13, S.num K.b)]) K
  let c := windowTables (with' S ((12, seeded S true) :: (List.range 4).map fun j => (40 + j, kept S (vals t) (4 + j)))) K
  let table (j : Nat) := f S "table" ((List.range (32 / K.chain.tables)).map fun e => nth S (vals c) (1 + (2 * (windowPlaces K).idxOf (j / 2, e) + j % 2)))
  .fork [] (f S "below" [x, S.num K.p]) (.fork [] (f S "below" [y, S.num K.p]) (.fork (needs t) (isZero S (nth S (vals t) 1))
    (match go ([(11, S.num (K.extra 0)), (16, S.num (K.extra 1)), (17, S.num (K.extra 2)), (24, kept S (vals c) 65), (25, kept S (vals c) 66)] ++ (List.range (2 * K.chain.tables)).map fun j => (100 + j, table j)) with
      | .ret n v => .ret (needs c ++ n) v | .fork n a b d => .fork (needs c ++ n) a b d | .more => .more) bad) bad) bad

/-- compare, after runs with the conditions n -/
def comparing (n : Needs δ) (r x zz : δ) : RTree δ :=
  let test (r : δ) := f S "check" [S.num 1, r, S.num K.p]
  let turn (r : δ) (next : RTree δ) : RTree δ :=
    let c := compare (with' S [(10, r), (20, x), (22, zz)])
    .fork (needs c) (isZero S (nth S (vals c) 1)) (.ret [] [isZero S (nth S (vals c) 2)]) next
  let r1 := f S "add" [r, S.num K.n]
  .fork n (test r) (turn r (.fork [] (test r1) (turn r1 (.fork [] (test (f S "add" [r1, S.num K.n])) .more (status S 1))) (status S 1))) .more

/-- Half h of the entry for the digit d in the table whose halves are inputs t and t + 1 -/
def fetched (t : Nat) (d : δ) (h : Bool) : δ :=
  if !h then f S "scan.x" [S.inp t, d] else
    let x := S.cast (f S "scan.x" [S.inp (t + 1), d])
    if K.apart then S.get (S.mul x (S.cast (f S "sign" [d, S.get x]))) else f S "scan.n" [S.inp (t + 1), d]
/-- The table of point j of a public sum, and for j = n that of the start -/
def side (n j : Nat) : Nat :=
  let s := K.shape 0
  if j = n then 300 + 2 * s.count else (if j / s.columns < s.count then 300 else 400) + 2 * (j / s.columns % s.count)
/-- pick: the n points for the digits ds as inputs from 1000 on, and the start as 30 and 31 -/
def picking (ds : List δ) (n : Nat) (h : Nat) : δ :=
  if h = 30 ∨ h = 31 then fetched S K (side K n n) (nth S ds n) (h == 31)
  else if h < 1000 then S.inp h
  else if h < 1000 + n then fetched S K (side K n (h - 1000)) (nth S ds (h - 1000)) false
  else fetched S K (side K n (h - 1000 - n)) (nth S ds (h - 1000 - n)) true
def pickNeeds (ds : List δ) (n : Nat) (top : Bool := false) : Needs δ :=
  (List.range (n + if top then 0 else 1)).flatMap fun j => [("scan.x", [S.inp (side K n j), nth S ds j]), (if K.apart then "scan.x" else "scan.n", [S.inp (side K n j + 1), nth S ds j])]

/-- scalars; go gets the conditions and r, u2, u1 -/
def scalars' (n : Nat) (go : Needs δ → δ → δ → δ → RTree δ) (bad : RTree δ := status S 1) : RTree δ :=
  let t := scalars (with' S [(0, S.inp 5), (1, S.inp 6), (12, digest S K n)]) K
  .fork (opening S ++ fine S ++ (needs t).filter (·.1 == "status")) (nth S (vals t) 0) bad (go (needs t) (nth S (vals t) 1) (nth S (vals t) 2) (nth S (vals t) 3))

/-- The two multiples apart -/
def apart (tables : List (Nat × δ)) (r u2 u1 : δ) : RTree δ :=
  let key (u : δ) := onceKey (with' S ((11, u) :: tables)) K
  let a := key u2
  let d := onceDigits (with' S [(12, u1)]) K
  let m := (K.shape 0).count * (K.shape 0).columns
  let s := onceG (with' S ((List.range 4).map fun j => (20 + j, kept S (vals a) (1 + j))) (picking S K (vals d).tail m)) K
  let u := reduce S K (f S "add" [u2, u2])
  .fork (needs a) (isZero S u1) (comparing S K [] r (kept S (vals a) 1) (kept S (vals a) 3)) <|
  .fork (needs d ++ pickNeeds S K (vals d).tail m ++ needs s) (nth S (vals s) 0) .more <| .fork [] (isZero S (nth S (vals s) 2))
    (.fork [] (isZero S (nth S (vals s) 1))
      (comparing S K (("reduce", [S.num K.n, f S "add" [u2, u2]]) :: needs (key u)) r (kept S (vals (key u)) 1) (kept S (vals (key u)) 3)) (status S 1))
    (comparing S K [] r (kept S (vals s) 3) (kept S (vals s) 4))

/-- comb_of_bytes without a shape, and POINT_CHECK; go gets the point. -/
def located (bad : RTree δ) (go : List (Nat × δ) → RTree δ) : RTree δ :=
  let x := load S K 3
  let y := load S K 4
  let t := pointCheck (with' S [(13, S.num K.b), (16, x), (17, y)])
  .fork [] (f S "below" [x, S.num K.p]) (.fork [] (f S "below" [y, S.num K.p]) (.fork (needs t) (nth S (vals t) 0) bad (go [(16, x), (17, y)])) bad) bad

def verifyOnce (n : Nat) (bad : RTree δ) : RTree δ :=
  point S K false bad fun tables => scalars' S K n (bad := bad) fun N r u2 u1 =>
    let d := bothDigits (with' S [(12, u1), (11, u2)]) K
    let m := (K.shape 0).count * (K.shape 0).columns
    let ds := (vals d).tail.take (m + 1)
    let s := bothSum (with' S ((11, u2) :: (13, nth S (vals d) (m + 2)) :: tables) (picking S K ds m)) K
    .fork (N ++ needs d ++ pickNeeds S K ds m ++ needs s) (isZero S (nth S (vals s) 1)) (apart S K tables r u2 u1)
      (comparing S K [] r (kept S (vals s) 2) (kept S (vals s) 3))

/-- sum_by: status, F², X and F² -/
def summedBy (point : List (Nat × δ)) (u2 u1 : δ) : RTree δ :=
  if K.opens then
    let o := openPair (with' S ((11, u2) :: (12, u1) :: (18, S.num 1) :: point)) K
    let s := openSum (with' S ([44, 45, 46, 16, 17, 18].zipIdx.map fun h => (h.1, nth S (vals o) (1 + h.2)))) K
    .ret (needs o ++ needs s) (vals s) else
  if K.sums then routineSum (with' S ((11, u2) :: (12, u1) :: (18, S.num 1) :: point)) K else
  let a := timesKey (with' S ((11, u2) :: (18, S.num 1) :: point)) K
  let d := onceDigits (with' S [(12, u1)]) K
  let m := (K.shape 0).count * (K.shape 0).columns
  let s := onceG (with' S ((List.range 4).map fun j => (20 + j, kept S (vals a) (1 + j))) (picking S K (vals d).tail m)) K
  .ret (needs a ++ needs d ++ pickNeeds S K (vals d).tail m ++ needs s) [nth S (vals s) 0, nth S (vals s) 2, nth S (vals s) 3, nth S (vals s) 4]

def verify (n : Nat) : RTree δ :=
  if K.times || K.opens then located S K (status S 1) fun point => scalars' S K n fun N r u2 u1 =>
    let s := summedBy S K point u2 u1
    .fork N (isZero S u1) (verifyOnce S K n .more) <| .fork (needs s) (nth S (vals s) 0) .more <| .fork [] (isZero S (nth S (vals s) 1)) (verifyOnce S K n .more)
      (comparing S K [] r (kept S (vals s) 2) (kept S (vals s) 3))
  else verifyOnce S K n (status S 1)

def verifyPrepared (n : Nat) : RTree δ :=
  .fork [] (S.call "items" 0 [S.inp 7]) (scalars' S K n fun N r u2 u1 =>
    let d := prepared (with' S [(12, u1), (11, u2)]) K
    let m := 2 * (K.shape 0).count * (K.shape 0).columns
    let s := preparedSum (with' S [] (picking S K (vals d).tail m)) K
    .fork (N ++ needs d ++ pickNeeds S K (vals d).tail m K.top ++ needs s) (isZero S (nth S (vals s) 1)) (verify S K n) (comparing S K [] r (kept S (vals s) 2) (kept S (vals s) 3)))
    (status S 1)

/-- 0 public_key, 1 ecdh, 2 sign, 3 verify, 4 verify_prepared, 5 ecdh_prepared; n bytes of the digest are read.  With early, the run on secrets is left out. -/
def api (a n : Nat) (early : Bool := false) : RTree δ :=
  match a with
  | 0 => if early then .ret [] [] else program S K 0
  | 1 => if K.times then located S K (.ret [] (S.num 1 :: .replicate K.size (S.num 0))) fun point => if early then .ret [] [] else onPoint.shared (with' S ((12, seeded S true) :: point)) K K.hom else
    if K.method = 0 then point S K true (.ret [] (S.num 1 :: .replicate K.size (S.num 0))) fun tables => if early then .ret [] [] else times (with' S tables) K 2 false else
    windowPoint S K (.ret [] (S.num 1 :: .replicate K.size (S.num 0))) fun tables => if early then .ret [] [] else byMethod (with' S tables) K
  | 2 => if early then .ret [] [] else match program (with' S [(12, digest S K n)]) K 2 with
    | .ret N v => .ret (fine S ++ N) v
    | t => t
  | 3 => verify S K n
  | 5 => .fork [] (S.call "items" 0 [S.inp 7]) (if early then .ret [] [] else times (with' S [(12, seeded S true)]) K 3 false) (.ret [] (S.num 1 :: .replicate K.size (S.num 0)))
  | _ => verifyPrepared S K n

/-- The path on which the run on secrets is reached -/
def opens (a : Nat) (π : List Bool) : Bool := if a = 1 ∧ K.times then π == [true, true, false] else π.all id

def paths : RTree δ → List (List Bool)
  | .ret .. => [[]]
  | .fork _ _ a b => (paths a).map (true :: ·) ++ (paths b).map (false :: ·)
  | .more => []

/-- The tests along a path with their conditions, or (whole) the results with all conditions. -/
def along (whole : Bool) : RTree δ → List Bool → RTree δ
  | .ret n v, [] => if whole then .ret n v else .ret [] []
  | .fork n c a b, x :: π => match along whole (if x then a else b) π with
    | .ret n' v => .ret (n ++ n') (if whole then v else c :: v)
    | t => t
  | _, _ => .more

def expected (w : Bool) (a n : Nat) (π : List Bool) : RTree δ := lower (along w (api (lift (cap S)) K a n !w) π)
end Expect

/-- The first t results, and the statements that they need. -/
def firstOf (f : Isa.Fn) (t : Nat) : Isa.Fn :=
  let top := ((f.outs.take t).map fun | .n i => i + 1 | _ => 0).foldl max 0
  let k := (f.body.foldl (fun (s : Nat × Nat) x => if s.1 < top then (s.1 + x.width, s.2 + 1) else s) (f.nIn, 0)).2
  ⟨f.nIn, f.body.take k, f.outs.take t⟩
def restOf (f : Isa.Fn) (t : Nat) : Isa.Fn := ⟨f.nIn, f.body, f.outs.drop t⟩
def testsWant (t : Nat) : List Arg := (List.range t).map fun j => .data 0 [j]
def resultWant (bytes : Nat) : List Arg := .data 0 [0] :: (List.range bytes).map fun j => .bits (1 + j / 8) (8 * (j % 8)) 8
def outBytes (size a : Nat) : Nat := [2 * size, size, 2 * size, 0, 0, size].getD a 0

/-- With all lanes, or without those whose conditions fail for r and s out of range. -/
def eitherCheck (le : Nat → Nat → Bool) (means : Nat → List Lane) (given : List Given) (f : Isa.Fn) (want : List Arg)
    (E : Sig (Option Poly) (Option DT) → RTree (Option DT)) : Bool :=
  netCheck le means rawBase given f want noNeed E ||
    netCheck le (fun g => (means g).filter fun L => !["inverse", "mul", "reduce"].contains L.name) rawBase given f want noNeed E

def unit : Sig Unit Unit := ⟨⟨(), (), fun _ _ => (), fun _ _ => (), fun _ _ => ()⟩, id, id, fun _ _ _ => (), fun _ => (), fun _ => ()⟩

/-- fn π has the results: the tests of the path, the status, the cells of the output. -/
def Dump.apiOk (D : Dump) (a n : Nat) (given : List Given) (le : Nat → Nat → Bool) (fn : List Bool → Isa.Fn × (Nat → List Lane)) (apart : Bool := false) : Bool :=
  let K := D.consts apart
  (Expect.paths (Expect.api unit K a n)).all fun π =>
    let (f, means) := fn π
    let g := firstOf f π.length
    g.outs.all (·.lt (g.nIn + (g.body.map (·.width)).sum)) &&
    eitherCheck le means given g (testsWant π.length) (Expect.expected · K false a n π) &&
    eitherCheck le means given (restOf f π.length) (resultWant (outBytes K.size a)) (Expect.expected · K true a n π) &&
    (!Expect.opens K a π || (if a < 2 ∨ a = 5 then [0] else if a = 2 then [0, 1] else []).all fun h =>
      refuseCheck le means rawBase given (restOf f π.length) (resultWant (outBytes K.size a)) (loaded h K.size, .num K.n))

end NistP.Small
