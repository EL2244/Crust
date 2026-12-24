import NistP.Small.Check.Api
/-! # Parts of the trees of check_claim and verify_even (not trusted: Small/Extra/Apart.lean) -/
namespace NistP.Small.Expect
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ : Type} (S : Sig α δ) (K : Consts)

/-- equal_to, after runs with the conditions n: the sum is X, N, F², F³ from place j of v on. -/
def equalTo (n : Needs δ) (x y : δ) (v : List δ) (j : Nat) (same different unknown : RTree δ) : RTree δ :=
  let e := equal (with' S ((10, x) :: (11, y) :: (List.range 4).map fun i => (20 + i, kept S v (j + i))))
  .fork (n ++ needs e) (isZero S (nth S (vals e) 2)) unknown (.fork [] (isZero S (nth S (vals e) 1)) same different)

/-- apart; go gets the conditions and the values with the place of the sum, which is not the point at infinity. -/
def apartTo (tables : List (Nat × δ)) (u2 u1 : δ) (go : Needs δ → List δ → Nat → RTree δ) : RTree δ :=
  let key (u : δ) := onceKey (with' S ((11, u) :: tables)) K
  let a := key u2
  let d := onceDigits (with' S [(12, u1)]) K
  let m := (K.shape 0).count * (K.shape 0).columns
  let s := onceAll (with' S ((List.range 4).map fun j => (20 + j, kept S (vals a) (1 + j))) (picking S K (vals d).tail m)) K
  let u := reduce S K (f S "add" [u2, u2])
  .fork (needs a) (isZero S u1) (go [] (vals a) 1) <|
  .fork (needs d ++ pickNeeds S K (vals d).tail m ++ needs s) (nth S (vals s) 0) .more <| .fork [] (isZero S (nth S (vals s) 2))
    (.fork [] (isZero S (nth S (vals s) 1)) (go (("reduce", [S.num K.n, f S "add" [u2, u2]]) :: needs (key u)) (vals (key u)) 1) (status S 1)) (go [] (vals s) 3)

def sub (a b : δ) : δ := f S "sub" [a, b]
def below (a : δ) (m : Nat) : δ := f S "below" [a, S.num m]
def odd (a : δ) : δ := f S "odd" [a]
def signsOf (h : Nat) (a : δ) : δ := f S "shift" [f S "add" [a, S.num (2 ^ h)], S.num 1]

def opposite (x : δ) : δ := reduce S K (sub S (S.num K.n) x)
def turning (x : δ) : String × List δ := ("reduce", [S.num K.n, sub S (S.num K.n) x])

/-- shorten, which may give any u and v, and short_pair; go gets the conditions, T2, T1 and the point whose scalar has grown. -/
def shortened (k1 k2 : δ) (unknown : RTree δ) (go : Needs δ → δ → δ → Nat → RTree δ) : RTree δ :=
  let n := S.num K.n
  let h := 3 * across K
  let k := reduce S K (f S "add" [k2, k2])
  let u := S.call "short" 0 [k]
  let v := S.call "short" 1 [k]
  let minus := sub S (S.num 0) v
  let rest (N : Needs δ) (size k g : δ) : RTree δ :=
    let big := wmul S K size (S.num K.rr)
    let t := f S "add" [signsOf S h (sub S u (S.num (2 ^ (across K + 1)))), f S "up" [signsOf S h minus, S.num h]]
    let on (i : Nat) := let a := if i = 2 then f S "add" [wmul S K g big, f S "shift" [f S "add" [n, S.num 1], S.num 1]] else wmul S K g big; go [("mul", [n, g, big]), ("reduce", [n, a])] (reduce S K a) t i
    .fork N (below S size (2 ^ h)) (.fork [("mul", [n, size, S.num K.rr]), ("mul", [n, k, big])] (isZero S (sub S (wmul S K k big) u))
      (.fork [] (odd S u) (.fork [] (odd S v) (on 2) (on 1)) (.fork [] (odd S v) (on 0) unknown)) unknown) unknown
  .fork [("reduce", [n, f S "add" [k2, k2]])] (f S "shift" [k, S.num 574]) .more <| .fork [] (below S u (2 ^ h))
    (.fork [] (f S "shift" [v, S.num 575]) (rest [turning S K k, turning S K k1] minus (opposite S K k) (opposite S K k1)) (rest [] v k k1)) unknown

end NistP.Small.Expect
