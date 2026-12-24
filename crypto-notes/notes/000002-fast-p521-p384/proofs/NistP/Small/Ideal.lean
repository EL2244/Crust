import NistP.Small.Meaning
import NistP.SmallBase.Math.Ecdsa
import NistP.Small.Check.Shorten
/-!
# What the instructions on numbers give (part of the statements)

A number is described by itself, bytes by their values, half of a table (all x, or all 2y) by the residues of its entries.
The mask ok is 0 or ones.  R is the number by which WMUL divides.
-/
namespace NistP.Small
open Classical NistP.SmallBase NistP.SmallBase.Trace

def ones : ℕ := 2 ^ 64 - 1

/-- The digit of column j for the teeth from lo to top. -/
def digitAt (columns lo top u j : ℕ) : ℕ :=
  let low := Shape.index ⟨columns, 0, 0, 0, 0⟩ u j lo (top - lo)
  if u.testBit (columns * top + j) then 2 * low else 2 * (2 ^ (top - lo) - 1 - low) + 1

/-- What whole multiplications give: coordinates of a multiple, of which there are many. -/
class Routines where
  fn : String → List (List ℕ) → List (List ℕ)
instance (priority := low) Routines.none : Routines := ⟨fun _ _ => []⟩

variable [Routines] (C : Curve) (R : C.S)

/-- A word that is zero if the nine words of a and b and those of c and d agree -/
def apartWord (a b c d : ℕ) : ℕ :=
  let w (x i : ℕ) := x / 2 ^ (64 * i) % 2 ^ 64
  (List.range 9).foldl (fun s i => s ||| ((w a i ^^^ w b i) ||| (w c i ^^^ w d i))) 0

noncomputable def gives : String → List (List ℕ) → List (List ℕ)
  | "id", l => l
  | "set", [a] => [a]
  | "table", l => [l.flatten]
  | "base", l => Routines.fn "base" l
  | "times", l => Routines.fn "times" l
  | "open base", l => Routines.fn "open base" l
  | "open times", l => Routines.fn "open times" l
  | "ext", [[w], [lo], [len]] => [[w / 2 ^ lo % 2 ^ len]]
  | "join", l => [[l.flatten.foldr (· + 2 ^ 64 * ·) 0]]
  | "items", [b] => b.map ([·])
  | "load", l => [[l.flatten.foldl (256 * · + ·) 0]]
  | "check", [ok, a, m] => [[if 0 < a.headD 0 ∧ a.headD 0 < m.headD 0 then ok.headD 0 else 0]]
  | "store", [[ok], a, [n]] => (List.range n).map fun j => [if ok = 0 then 0 else a.headD 0 / 256 ^ (n - 1 - j) % 256]
  | "status", [[ok]] => [[if ok = 0 then 1 else 0]]
  | "add", [[a], [b]] => [[(a + b) % 2 ^ 576]]
  | "reduce", [[m], [a]] => [[a % m]]
  | "mul", [_, [a], [b]] => [[((a : C.S) * b / R).val]]
  | "inverse", [[m], [a]] => [[if m = C.n then (R / 2 / (a : C.S)).val else ((a : C.F)⁻¹).val]]
  | "divide", [[a], [b]] => [[((b : C.F) / a).val]]
  | "pair", [[a], [b], [k]] => [[((b : C.F) / a).val], [(R / 2 / (k : C.S)).val]]
  | "digits", [[c], [lo], [top], [u]] => ((List.range c).map fun j => [digitAt c lo top u j]) ++ [[0], [1]]      -- and the two values of the tag bit above a digit
  | "windows", [[c], [u]] => ((List.range c).map fun j => [digitAt 1 (6 * j) (6 * j + 5) u 0]) ++ [[0], [1]]
  | "sign", [d] :: _ => [[if d % 2 = 1 then C.p - 1 else 1]]
  | "below", [[a], [m]] => [[if a < m then 1 else 0]]
  | "apart", [[a], [b], [c], [d]] => [[apartWord a b c d]]
  | "zero", [[a]] => [[if a = 0 then 1 else 0]]
  | "shift", [[a], [k]] => [[a / 2 ^ k]]
  | "mark", [[a]] => [[a % 2 ^ 256 + 2 ^ 256 + a / 2 ^ 320 * 2 ^ 320]]      -- word 4 becomes 1
  | "sub", [[a], [b]] => [[(a + (2 ^ 576 - b)) % 2 ^ 576]]
  | "odd", [[a]] => [[a % 2]]
  | "up", [[a], [k]] => [[a * 2 ^ k % 2 ^ 576]]
  | "short", l => let x := Shorten.shorten (3 * ((C.bits + 5) / 6)) ⟨C.n, (l.headD []).headD 0, 0, 1⟩; [[x.u₁ % 2 ^ 576], [x.v₁ % 2 ^ 576]]
  | "scan.x", [t, [d]] => [[t.getD (d / 2) 0]]
  | "scan.n", [t, [d]] => [[((if d % 2 = 1 then -1 else 1) * (t.getD (d / 2) 0 : C.F)).val]]
  | _, _ => []

def asks : String → List (List ℕ) → Prop
  | "set", [[a]] => a < C.p
  | "store", [[ok], _, _] | "status", [[ok]] => ok = 0 ∨ ok = ones
  | "reduce", [[m], [a]] => a < 2 * m
  | "mul", [[m], [a], [b]] => m = C.n ∧ a < m ∧ b < m
  | "inverse", [[m], [a]] => (m = C.n ∨ m = C.p) ∧ a < m
  | "divide", [[a], [b]] => (0 < a ∧ a < C.p) ∧ b < C.p
  | "pair", [[a], [b], [k]] => (0 < a ∧ a < C.p) ∧ b < C.p ∧ 0 < k ∧ k < C.n
  | "scan.x", [t, [d]] | "scan.n", [t, [d]] => d / 2 < t.length
  | f, _ => f ∈ ["id", "load", "check", "add", "digits", "windows", "sign", "below", "apart", "zero", "shift", "table", "mark", "base", "times", "open base", "open times", "sub", "odd", "up", "short"]

def free (f : String) : Bool := ["id", "load", "check", "add", "digits", "windows", "sign", "below", "apart", "zero", "shift", "table", "mark", "sub", "odd", "up", "short"].contains f

noncomputable def ideal : Ideal := ⟨gives C R, asks C⟩

end NistP.Small
