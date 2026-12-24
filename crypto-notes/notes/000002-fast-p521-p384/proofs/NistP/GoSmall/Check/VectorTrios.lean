import NistP.GoSmall.Check.Vectors
/-!
# trios_arm64.go (part of the statements)

Class 16 bounds what all methods take.  On P-384 the products and sums give class 17, which is hardly negative; double and steps take it.
-/
namespace NistP.GoSmall.Trace.Trios

def apart (a n b k : Nat) : Bool := a + n ≤ b || b + k ≤ a

section
variable (L : Nat)      -- limbs
def el (i c : Nat) : Src := inPlanes L 680 192 i c
/-- The three elements that the products add. -/
def addend : List Src := [0, 1, 2].map fun j => ⟨(List.range L).map (4 * · + j), 21⟩
/-- The places for spills, counts and addresses. -/
def spills : List Nat := List.range' 36 150
def lost (l : List Nat) : List Nat := l.flatMap fun i => (el L i 0).cells
/-- The n elements from i on, with two before and two behind. -/
def around (i n : Nat) : List (Nat × Nat) := (List.range L).map fun k => (190 + 680 * k + i, n + 4)
def chained (c : Chain) (ins outs : List Src) : List (Src × Elem) := outs.zipIdx.map fun x => (x.1, .chain c ins x.2)

def products (d a b n period : Nat) : Option Task :=
  if 1 ≤ n ∧ d + n ≤ 668 ∧ a + n ≤ 668 ∧ b + period ≤ 668 ∧ (d = a ∨ apart d n a n) ∧
      (period = 1 ∨ period = n ∧ d = b ∨ (period = n ∨ 0 < period ∧ period % (12 - L) = 0 ∧ n % period = 0) ∧ apart d n b period) then
    some { lanes := (List.range n).map (fun i => (el L (d + i) 17, .mul (el L (a + i) 16) (el L (b + i % period) 16))) ++ (addend L).map fun x => (x, .lin [x] [])
           junk := spills ++ lost L [672, 673, 674, 675, 676, 677], beside := around L a n ++ around L b period ++ around L 672 2 }
  else none

def sum (d a b n sign : Nat) : Option Task :=
  if 1 ≤ n ∧ d + n ≤ 668 ∧ a + n ≤ 668 ∧ b + n ≤ 668 ∧ (d = a ∨ apart d n a n) ∧ (d = b ∨ apart d n b n) ∧ (sign = 0 ∨ sign = 2 ^ 64 - 1) then
    some { lanes := (List.range n).map fun i => (el L (d + i) 17, (if sign = 0 then Elem.add else .sub) (el L (a + i) 16) (el L (b + i) 16))
           beside := around L a n ++ around L b n }
  else none

def move (known : Nat → Nat) (d a n step : Nat) : Option Task :=
  let cls (i : Nat) := let c := known (192 + i); if c / 16 = 1 then c else 17
  if 1 ≤ n ∧ d + n ≤ 668 ∧ a + n * step ≤ 676 ∧ (step = 0 ∨ step = 1 ∧ apart d n a n) then
    some { lanes := (List.range n).map fun i => (el L (d + i) (cls (a + i * step)), .lin [el L (a + i * step) (cls (a + i * step))] []), beside := around L a (n * step) }
  else none

def double (s n : Nat) : Option Task :=
  let state := [4, 5, 6, 7].map fun i => el L (s + i) 17
  if 1 ≤ n ∧ n < 2 ^ 16 ∧ s + 16 ≤ 668 then
    some { lanes := chained (.doubles n) state state, junk := spills ++ lost L ([0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15].map (s + ·)) }
  else none

def steps (s x y n : Nat) : Option Task :=
  let state := [16, 10, 12, 15, 13, 17].map fun i => el L (s + i) 17
  if 1 ≤ n ∧ 1 ≤ x ∧ s + 24 ≤ 668 ∧ x + n ≤ 668 ∧ y + n ≤ 668 ∧ apart s 24 (x - 1) (n + 1) ∧ apart s 24 y n then
    some { lanes := chained (.ahead n) (state ++ (List.range (n + 1)).map (fun j => el L (x - 1 + j) 16) ++ (List.range n).map fun j => el L (y + j) 16) state ++
             (addend L).map (·, .lin [] [])
           junk := spills ++ lost L ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 14, 18, 19, 20, 21, 22, 23].map (s + ·)) }
  else none

/-- Four entries of x (negate 0) or y (1), from that half of a table of up to 256 entries. -/
def scan (len off count : Nat) : List Nat → Option Scan
  | [d, negate] =>
    if count = 4 ∧ d + 4 ≤ 676 ∧ negate ≤ 1 ∧ off = negate * (len / 2) ∧ len % (8 * L) = 0 ∧ 0 < len ∧ len ≤ 512 * L then
      some { slots := [.num d, .table off, .num (len / 2), .unused, .digits, .unused, .unused, .num negate], count := 4
             lanes := (List.range 4).map fun j => (el L (d + j) 16, j, negate) }
    else none
  | _ => none
end

def range384 : Nat → List (Int × Int)
  | 17 => .replicate 8 (-2 ^ 44, 2 ^ 48 + 2 ^ 44) | 21 => .replicate 8 (0, 0) | _ => .replicate 8 (-(2 ^ 48 + 2 ^ 44), 2 ^ 48 + 2 ^ 44)
def range521 : Nat → List (Int × Int)
  | 21 => .replicate 9 (0, 0) | _ => .replicate 8 (-(2 ^ 57 + 2 ^ 7), 2 ^ 57 + 2 ^ 7) ++ [(-(2 ^ 56 + 2 ^ 7), 2 ^ 56 + 2 ^ 7)]

def vector (c : String) (L width : Nat) (range : Nat → List (Int × Int)) : Vector where
  name := "trios"; format := "trioFormat"; tag := [.int L]; limbs := .signed; bits := (List.range L).map (width * ·); planes := L
  aside := 186; first := 192; size := 192 + 9 * 680; gap := 190; stride := 680; spare := 672; always := addend L; range := range; cut := 17
  suffix := c; units := ["products", "sum", "move", "double", "steps"]
  task u known args := match args with
    | [d, a, b, n, k] => if u = "products" then products L d a b n k else if u = "sum" then sum L d a b n k else none
    | [d, a, n, k] => if u = "move" then move L known d a n k else if u = "steps" then steps L d a n k else none
    | [s, n] => if u = "double" then double L s n else none
    | _ => none
  halved := true; scan := scan L
  place secret len i y := (List.range L).map fun k => if secret = 1 then y * ((len + 1) / 2) + i / 4 * (4 * L) + 4 * k + i % 4 else (2 * i + y) * L + k

end Trios
def trios384 : Vector := Trios.vector "384" 8 48 Trios.range384
def trios521 : Vector := Trios.vector "521" 9 58 Trios.range521

end NistP.GoSmall.Trace
