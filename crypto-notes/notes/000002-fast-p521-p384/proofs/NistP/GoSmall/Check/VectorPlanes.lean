import NistP.GoSmall.Check.Vectors
/-!
# The field `planes`, for IFMA (part of the statements)

Classes: 16 is loose, 17 fresh (products, sums, tables), 18 what `double` leaves.  The first 200 words of plane 11 take what products spill.
-/
namespace NistP.GoSmall.Trace.Planes

/-- The largest limbs.  P-384 has eight of 48 bits; P-521 has four of 48 bits and seven of 47. -/
def most (big : Bool) (c : Nat) : List Int :=
  if c = 21 then .replicate (if big then 11 else 8) 0
  else if big then ([48, 48, 48, 48] ++ List.replicate 7 47).map fun w => if c = 17 then 2 ^ w + 2 ^ 13 else if c = 18 then 2 ^ (w + 4) else 2 ^ (w + 1) - 2
  else .replicate 8 (if c = 17 then 9 * 2 ^ 45 else if c = 18 then 6 * 2 ^ 48 else 3 * 2 ^ 48 - 1)

variable (planes : Nat)
def el (i c : Nat) : Src := inPlanes planes 1032 0 i c
def spills : List Nat := List.range' (11 * 1032) 200
/-- The n elements from i on, and four behind them. -/
def run (i n : Nat) : List (Nat × Nat) := (List.range planes).map fun k => (1032 * k + i, n + 4)
def room (i n : Nat) : Bool := i + n + 4 ≤ 1032
def apart (a n b k : Nat) : Bool := a + n ≤ b || b + k ≤ a

/-- d[i] = f(a[i], b[i mod period]) for i < n, in blocks of `width`: what a block reads is not among what those before it have written. -/
def blocks (width d a b n period : Nat) (f : Nat → Nat → Nat → Src × Elem) (junk : List Nat) : Option Task :=
  if room d n ∧ room a n ∧ room b (min period n) ∧ period ≤ 1032 ∧ (period = 1 ∨ 0 < period ∧ period % width = 0 ∨ 0 < period ∧ n ≤ period) ∧
      (d ≤ a ∨ a + n ≤ d) ∧ (n ≤ width ∨ apart d n b (min period n) ∨ n ≤ period ∧ d ≤ b) then
    some ⟨(List.range n).map fun i => f (d + i) (a + i) (b + i % period), junk, run planes d n ++ run planes a n ++ run planes b (min period n)⟩
  else none

def task (name : String) (known : Nat → Nat) : List Nat → Option Task
  | [d, a, b, n, period, pace] =>
    let product (width : Nat) := blocks planes width d a b n period (fun d a b => (el planes d 17, .mul (el planes a 16) (el planes b 16))) spills
    if pace < 2 ^ 64 ∧ name = "mul" then product 4 else if pace < 2 ^ 64 ∧ name = "wide" ∧ 0 < n ∧ n % 8 = 0 then product 8 else none
  | [d, a, b, n, last] =>
    if name = "sum" ∧ (last = 0 ∨ last = 2 ^ 64 - 1) then
      blocks planes 4 d a b n 1032 (fun d a b => (el planes d 17, (if last = 0 then Elem.add else .sub) (el planes a 18) (el planes b 16))) []
    else if name = "steps" ∧ last < 2 ^ 64 ∧ 0 < n ∧ 0 < a ∧ room d 16 ∧ room a n ∧ room b n ∧ apart d 20 (a - 1) (n + 1) ∧ apart d 20 b (n + 2) then
      let state (x : Nat) := [(15, 17), (16, 17), (17, x), (18, 17), (19, 17)].map fun e => el planes (d + e.1) e.2
      let ins := state 17 ++ (List.range (n + 1)).map (fun j => el planes (a - 1 + j) 17) ++ (List.range (n + 1)).map fun j => el planes (b + j) 16
      some ⟨(state 16).zipIdx.map fun x => (x.1, .chain (.turns n) ins x.2), (List.range 15).flatMap (fun i => (el planes (d + i) 17).cells) ++ spills, run planes b n⟩
    else none
  | [d, b, n, step] =>
    let cls (i : Nat) := if known i / 16 = 1 then known i else 21
    if name = "move" ∧ step ≤ 1 then blocks planes 4 d d b n (if step = 0 then 1 else 1032) (fun d _ b => (el planes d (cls b), .lin [el planes b (cls b)] [])) [] else none
  | [d, n, pace] =>
    if name = "double" ∧ pace < 2 ^ 64 ∧ 0 < n ∧ n ≤ 1032 ∧ room d 4 then
      let state (c : Nat) := (List.range 4).map fun j => el planes (d + 4 + j) c
      some ⟨(state 18).zipIdx.map fun x => (x.1, .chain (.doubles n) (state 17) x.2), (List.range 4).flatMap (fun i => (el planes (d + i) 17).cells) ++ spills, []⟩
    else none
  | _ => none

/-- The table has 1 to 32 groups of eight entries. -/
def scan (len off count : Nat) : List Nat → Option Scan
  | [d, a] =>
    if off = 0 ∧ 0 < count ∧ count ≤ 96 ∧ room d count ∧ room a count ∧ apart d count a count ∧ len ∈ (List.range' 1 32).map (16 * planes * ·) then
      some ⟨[.num d, .num a, .digits, .num count, .unused, .table 0, .num len, .unused], count,
        (List.range count).flatMap fun j => [(el planes (d + j) 17, j, 0), (el planes (a + j) 16, j, 1)], [], run planes d count ++ run planes a count, 16⟩
    else none
  | _ => none

/-- Public entries lie one after the other, secret ones in groups of eight, limb by limb. -/
def place (secret _len i y : Nat) : List Nat :=
  (List.range planes).map fun k => if secret = 1 then i / 8 * 16 * planes + (y * planes + k) * 8 + i % 8 else (2 * i + y) * planes + k

end Planes

def planes (big : Bool) : Vector :=
  let planes := if big then 11 else 8
  let bits := if big then [0, 379, 237, 95, 474, 332, 190, 48, 427, 285, 143] else [0, 48, 96, 144, 192, 240, 288, 336]
  { name := "planes", format := "format", tag := .items planes :: bits.map fun (n : Nat) => .int n, planes, size := 12 * 1032, bits
    range c := (Planes.most big c).map (0, ·), units := ["mul", "wide", "sum", "move", "double", "steps"], paced := ["mul", "wide", "double", "steps"], task := Planes.task planes
    cut := 17, stored := 17, suffix := if big then "521" else "384", scan := Planes.scan planes, place := Planes.place planes }

end NistP.GoSmall.Trace
