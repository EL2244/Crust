import NistP.GoSmall.Check.VectorPlanes
/-!
# The field `pairs`, for AVX2 (part of the statements)

Classes: 16 for all elements, 17 for products, 19 for the sums X and w of a step.  The first 272 words of plane 10 are the scratch of the products.
-/
namespace NistP.GoSmall.Trace.Pairs

/-- P-384 has 16 limbs of 24 bits; P-521 has 20 of 26 bits, the last of 27, and holds x/2. -/
def most (big : Bool) : List Int := if big then .replicate 19 (2 ^ 26 + 2 ^ 12) ++ [2 ^ 27 + 2 ^ 13] else .replicate 16 (2 ^ 24 + 2 ^ 18)
def range (big : Bool) : Nat → List (Int × Int)
  | 17 => (most big).map fun m => if big then (-4, m) else (-m / 2, m / 2)
  | 19 => (most big).map fun m => (-m, if big then 2 * m else m)
  | 21 => (most big).map fun _ => (0, 0)
  | _ => (most big).map fun m => (-m, m)

variable (planes : Nat)
def el (i c : Nat) : Src := inPlanes planes 1032 0 i c
def scratch : List Nat := List.range' (10 * 1032) 272
/-- The n elements from i on, and four behind them. -/
def run (i n : Nat) : List (Nat × Nat) := (List.range planes).map fun k => (1032 * k + i, n + 4)
def cells (l : List Nat) : List Nat := l.flatMap fun i => (el planes i 16).cells
def room (i n : Nat) : Bool := i + n + 4 ≤ 1032
def apart (a n b k : Nat) : Bool := a + n ≤ b || b + k ≤ a

def task (name : String) (known : Nat → Nat) : List Nat → Option Task
  | [d, a, b, n, last] =>
    if name = "mul" ∧ last ≤ 1 then Planes.blocks planes 4 d a b n (if last = 0 then 1 else 1032) (fun d a b => (el planes d 17, .mul (el planes a 16) (el planes b 16))) scratch
    else if name = "sum" ∧ (last = 0 ∨ last = 2 ^ 64 - 1) then
      Planes.blocks planes 4 d a b n 1032 (fun d a b => (el planes d 16, (if last = 0 then Elem.add else .sub) (el planes a 19) (el planes b 19))) []
    else none
  | [d, a, n, last] =>
    if name = "move" ∧ last ≤ 1 then Planes.blocks planes 4 d d a n (if last = 0 then 1 else 1032) (fun d _ a => (el planes d (known a), .lin [el planes a (known a)] [])) []
    else if name = "step" ∧ 0 < last ∧ 0 < a ∧ room d 20 ∧ room a last ∧ room n last ∧ apart d 24 (a - 1) (last + 1) ∧ apart d 24 n (last + 1) then      -- d, x, y, n
      let state := [(15, 16), (16, 16), (17, 19), (18, 19), (19, 17)].map fun x => el planes (d + x.1) x.2
      let ins := state ++ (List.range (last + 1)).map (fun j => el planes (a - 1 + j) 16) ++ (List.range (last + 1)).map fun j => el planes (n + j) 16
      some ⟨state.zipIdx.map fun x => (x.1, .chain (.turns last) ins x.2), cells planes ((List.range 15 ++ List.range' 20 4).map (d + ·)) ++ scratch, []⟩
    else none
  | [d, n] =>
    if name = "double" ∧ 0 < n ∧ n ≤ 1032 ∧ room d 8 then
      let state := (List.range 4).map fun j => el planes (d + 4 + j) 17
      some ⟨state.zipIdx.map fun x => (x.1, .chain (.doubles n) state x.2), cells planes ([0, 1, 2, 3, 8, 9, 10, 11].map (d + ·)) ++ scratch, []⟩
    else none
  | _ => none

/-- A half of the table, which has 8 or 16 groups of four entries, and eight digits, of which the first n serve. -/
def scan (len off count : Nat) : List Nat → Option Scan
  | [d, n, y] =>
    if count = 8 ∧ 1 ≤ n ∧ n ≤ 4 ∧ room d 0 ∧ y ≤ 1 ∧ off = y * (len / 2) ∧ len ∈ [8, 16].map (8 * planes * ·) then
      some ⟨[.num d, .num n, .table off, .num (len / 2), .unused, .digits, .unused, .unused, .num y], 8, (List.range n).map fun j => (el planes (d + j) 16, j, y), [], run planes d 0, 0⟩
    else none
  | _ => none

/-- In a secret table, four words have the low limbs of four entries and then their high limbs. -/
def place (secret len i y : Nat) : List Nat :=
  if secret = 1 then [0, 2].flatMap fun j => (List.range planes).map fun k => y * ((len + 1) / 2) + 4 * (i / 4 * planes + k) + j + i % 4 / 2
  else (List.range planes).map ((2 * i + y) * planes + ·)

end Pairs

def pairs (big : Bool) : Vector :=
  let planes : Nat := if big then 10 else 8
  { name := "pairs", format := "pairing", tag := [.int planes], suffix := if big then "Pairs521" else "Pairs384", limbs := .halves, bits := (List.range (2 * planes)).map ((if big then 26 else 24) * ·)
    scale := if big then 2 else 1, planes, size := 12 * 1032, range := Pairs.range big, units := ["mul", "sum", "move", "double", "step"], task := Pairs.task planes
    halved := true, scan := Pairs.scan planes, place := Pairs.place planes, woven := true }

end NistP.GoSmall.Trace
