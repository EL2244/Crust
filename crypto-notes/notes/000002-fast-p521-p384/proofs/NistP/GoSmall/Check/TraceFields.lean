import NistP.GoSmall.Check.WordUnits
import NistP.Spec.Params
/-!
# The primitives of the package (part of the statements)

Classes of an element in words: its weight (below 16), 32 and 33 for limbs within their widths, 34 for the limbs of the residue below p,
48 + k for the three of these from limb k on.  For vector code: 16 to 31 (`Vectors.lean`).
All limbs of a zero of class 0 or 21 are zero (`Link.zeros`).
-/
namespace NistP.GoSmall.Trace

/-- The two forms of one curve's elements. -/
structure Forms where
  name : String
  p : Nat
  words : Nat
  heaviest : Nat          -- the largest weight; 1 if sums carry
  vec : Vector := {}

def data (f : String) (written : List Nat := []) (result := "dat") : String × Prim := (f, { written, result })

def dataPrims : List (String × Prim) :=
  [data "words.setBytes" [0] "self", data "words.fillBytes" [1] "", ("words.add", { written := [0], over := some 1 }), data "words.isZero", data "modulus.inRange",
   data "modulus.mul", data "modulus.inverseGeneric", data "modulus.inverseByUnits", data "modulus.reduce", data "curve.leftmost" [1] "second", data "shape.digits" [1] "",
   data "PublicKey.standardVerify", data "touch", ("words.sub", { written := [0], over := some 2, result := "dat" }), ("words.halve", { written := [0], inPlace := true }), data "words.setLimbs" [0] "self", data "limbs.setWords" [0] "",
   ("readDER", { written := [0], inPlace := true, result := "dat" }), ("writeDER", { written := [0], inPlace := true, result := "dat" }), data "hashReset", data "hashWrite", data "hashSave" [0] "", data "hashLoad"]

/-- The function for which a primitive stands. -/
def meant (f : String) : String := if f = "modulus.inverseGeneric" ∨ f = "modulus.inverseByUnits" then "modulus.inverse" else f

namespace Forms
variable (F : Forms)

def prims : List (String × Prim) :=
  dataPrims ++ (["mul", "sqr", "add", "sub", "setWords", "put", "pick", "scan", "negate"].map fun m => data s!"element{F.name}.{m}" [] "") ++
  [data s!"element{F.name}.words", data "scanThree" [] ""] ++ wordUnits.map (data · [] "") ++ [data (F.vec.format ++ ".merge"), data (F.vec.format ++ ".split") [] "", data (F.vec.name ++ ".woven") [] "table", data (F.vec.format ++ ".entry") [] ""] ++
  (F.vec.units ++ ["scan"]).map fun u => data (u ++ F.vec.suffix) [] ""

def flat (a w : Nat) : Src := ⟨(List.range F.words).map (a + ·), w⟩
/-- Where the limbs of coordinate `y` (0 or 1) of entry `i` lie in a table of `n` words. -/
def place (lanes : Bool) (secret n i y : Nat) : List Nat :=
  if lanes then F.vec.place secret n i y
  else (List.range F.words).map fun j => if secret = 1 then y * (n / 2) + i / 4 * (4 * F.words) + 4 * j + i % 4 else (2 * i + y) * F.words + j
/-- The first `n` elements in words from cell `a` on. -/
def zeroWords (a n : Nat) : List Src := (List.range n).map fun i => F.flat (a + F.words * i) 0
/-- The `n` cells from `a` on, as such elements. -/
def zeroRun (a n : Nat) : List Src := F.flat (a + n - F.words) 0 :: F.zeroWords a (n / F.words)
def fits (z x : Nat) : Bool := z == x || z + F.words ≤ x || x + F.words ≤ z

def units (known : List Nat → Nat) (c : Call) : Option Act :=
  if c.name ∈ wordUnits ∧ c.name ∉ F.vec.names ∧ F.heaviest = 1 then (wordCall c.args).bind fun x => (wordTask c.name x.2.1 x.2.2).map (·.act (x.1 + ·)) else F.vec.act known c

def act (known : List Nat → Nat) (c : Call) : Option Act :=
  let t := (parts c.name).headD ""
  let m := (parts c.name).getD 1 ""
  let each (n : Nat) (f : Nat → Src × Elem) : Option Act := some { lanes := (List.range n).map f }
  if t = "element" ++ F.name then
    match m, c.args with
    | "sqr", [.cell z, .cell x] => if F.fits z x then each 1 fun _ => (F.flat z 1, .mul (F.flat x F.heaviest) (F.flat x F.heaviest)) else none
    | "setWords", [.cell z, v] => each 1 fun _ => (F.flat z 33, .cast "set" [v])
    | "words", [.cell x] => some { outs := [.get (F.flat x F.heaviest)] }
    | "put", [.cell x, .cells t n, .int (.ofNat step)] =>
      if 0 < step ∧ step * (F.words - 1) < n ∧ (x + F.words ≤ t ∨ t + n ≤ x) then
        each 1 fun _ => (⟨(List.range F.words).map (t + step * ·), 34⟩, .scale (F.flat x F.heaviest) "set" [.const 1])
      else none
    | "scan", [.cell z, .tab h off len, i] =>       -- a half of the table
      if off = 0 ∨ off = len then
        some { lanes := [(F.flat z 33, .cast (if off = 0 then "at.x" else "at.y") [.tab h 0 0, i])], needs := [("length", [.tab h 0 0, .int (2 * len : Nat)])] }
      else none
    | "pick", [.cell x, .cell n, t@(.tab h 0 len), d] =>
      if x + F.words ≤ n ∨ n + F.words ≤ x then
        some { lanes := [(F.flat x 33, .cast "pick.x" [t, d]), (F.flat n 32, .cast "pick.n" [t, d])], needs := [("length", [.tab h 0 0, .int len])] }
      else none
    | "negate", [.cell z, mask@(.dat _)] => each 1 fun _ => (F.flat z 32, .scale (F.flat z 32) "sign" [mask])
    | _, [.cell z, .cell x, .cell y] =>
      let weight (c : Nat) := if c < 16 then c else 1
      let (a, b) := (weight (known [x]), weight (known [y]))
      if !(F.fits z x && F.fits z y) then none
      else if m = "mul" then each 1 fun _ => (F.flat z 1, .mul (F.flat x F.heaviest) (F.flat y F.heaviest))
      else if m = "sub" then each 1 fun _ => (F.flat z 1, .sub (F.flat x F.heaviest) (F.flat y F.heaviest))
      else if m = "add" ∧ F.heaviest = 1 then each 1 fun _ => (F.flat z 1, .add (F.flat x 1) (F.flat y 1))
      else if m = "add" ∧ a + b ≤ F.heaviest then each 1 fun _ => (F.flat z (a + b), .add (F.flat x a) (F.flat y b))
      else none
    | _, _ => none
  else if m = "table done" then
    match c.args with
    | [.cells a n, _, .int (.ofNat k), _, _, .int (.ofNat secret)] =>
      some { outs := [.table secret n ((List.range k).flatMap fun i => [0, 1].map fun y => ⟨(F.place false secret n i y).map (a + ·), 34⟩)] }
    | _ => none
  else if t = "scanThree" then      -- the call for the last three limbs completes the elements
    match c.args with
    | .cell z :: .tab h off _ :: .int (.ofNat limbs) :: .int (.ofNat groups) :: .items 4 :: ds =>
      let half := 4 * limbs * groups
      let k := off % half / 4
      let part (e j : Nat) : Src := ⟨[e + j, e + j + 1, e + j + 2], 48 + j⟩
      let f := if off < half then "three.x" else "three.y"
      if limbs = F.words ∧ ds.length = 4 ∧ groups ≤ 64 ∧ off < 2 * half ∧ off % half = 4 * k ∧ k % 3 = 0 ∧ k + 3 ≤ limbs ∧ k ≤ z then
        some { lanes := ds.zipIdx.map fun (x, i) =>
                 let e := z - k + limbs * i
                 if k + 3 < limbs then (part e k, .cast f [.tab h 0 0, x]) else (F.flat e 33, .join ((List.range (k / 3)).map fun j => part e (3 * j)) f [.tab h 0 0, x])
               needs := [("length", [.tab h 0 0, .int (2 * half : Nat)])] }
      else none
    | _ => none
  else if t = "lent" then      -- what others may have done to an object of a pool: all but the elements that are kept zero is lost
    match c.args with
    | [.cells a n, .int (.ofNat k)] =>
      some { lanes := (if k = 0 then F.zeroWords a 1 else F.vec.kept a k).map fun x => (x, .lin [x] [])
             junk := ((List.range n).filter fun i => if k = 0 then F.words ≤ i else !F.vec.keeps k i).map (a + ·) }
    | _ => none
  else if c.args.any (· matches .cell _ | .cells ..) then F.units known c
  else some { outs := (List.range c.count).map (.fn (meant c.name) · c.args)
              needs := if t = "length" then [] else c.args.filterMap fun | .tab h _ len => some ("length", [.tab h 0 0, .int len]) | _ => none }

def layout : Layout :=
  ⟨F.p, fun c => if c / 16 = 1 then F.vec.planes else if 48 ≤ c then 3 else F.words, fun c c' => c == c' || c ≤ c' && c' < 16 || c / 16 == 1 && c' / 16 == 1 && ((F.vec.range c).zip (F.vec.range c')).all (fun x => x.2.1 ≤ x.1.1 && x.1.2 ≤ x.2.2) || 32 ≤ c' && c' ≤ c && c ≤ 34 || 32 ≤ c && c ≤ 34 && 1 ≤ c' && c' < 16, F.act⟩
end Forms

def forms384 (vec : Vector := {}) : Forms := { name := "384", p := params384.p, words := 6, heaviest := 1, vec }
def forms521 (vec : Vector := {}) : Forms := { name := "521", p := params521.p, words := 9, heaviest := 7, vec }

end NistP.GoSmall.Trace
