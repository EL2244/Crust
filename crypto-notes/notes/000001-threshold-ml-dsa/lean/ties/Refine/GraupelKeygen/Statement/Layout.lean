import Refine.GraupelKeygen.Statement.Runs
/-! # The layout of rounds 0 to 22

Section 4 of specs/graupel-keygen.md. A place numbers the slots of the 95 ciphertexts, then those of the 108 pairs, and then the
constant 1. Six stacks hold the long row and the 16 small rows. Twins take the places that the rows leave, and then 19 pairs
of ciphertexts. Free values take the empty slots of the squared ciphertexts. -/
noncomputable section
namespace Refine.GraupelKeygen.Layout
open Classical Aeneas Aeneas.Std Rust moulin_mpc

/-- The place of ciphertext j at position v of the stacks, which have 16,384 positions each. A stack has three ciphertexts of keys, and then three of masks. -/
def stack (v j : ℕ) : ℕ := 16384 * (6 * (v / 16384) + j) + v % 16384
/-- Mask k of the long row, which takes the positions 0 to 85,657 of the stacks, with three masks at each. -/
def longMask (k : ℕ) : ℕ := stack (k / 3) (3 + k % 3)
/-- The position of small row r in the stacks. -/
def small (r : ℕ) : ℕ := 85658 + r
/-- The left value (side 0) or the right value (side 1) of twin t. -/
def twin (t side : ℕ) : ℕ :=
  if t < 37890 then stack (85674 + t / 3) (t % 3 + 3 * side)
  else 16384 * (36 + 2 * ((t - 37890) / 16384) + side) + (t - 37890) % 16384
/-- Free value n. -/
def free (n : ℕ) : ℕ := if n < 11012 then 16384 * (72 + n / 5506) + 10878 + n % 5506 else 16384 * 74 + (n - 11012)
/-- The squared ciphertexts. -/
def squared : List ℕ := [50, 51] ++ (List.range 11).map (52 + 2 * ·) ++ List.range' 73 22
/-- The pairs: each key with each mask of a stack, the pairs of twins, and the squares. -/
def pairs : List (ℕ × ℕ) :=
  ((List.range 6).flatMap fun s => (List.range 3).flatMap fun g => (List.range 3).map fun l => (6 * s + l, 6 * s + 3 + g)) ++
    ((List.range 19).map fun b => (36 + 2 * b, 36 + 2 * b + 1)) ++ squared.map fun k => (k, k)
/-- The place of the product of the values at a and b, the lower place first. -/
def prod (a b : ℕ) : ℕ := 16384 * (95 + pairs.idxOf (a / 16384, b / 16384)) + a % 16384
/-- The place of the constant 1. -/
def one : ℕ := 16384 * (95 + 108)
/-- The sources of signs: the left values of the last 184,320 twins, and the first 163,464 free values. -/
def Source (a : ℕ) : Prop := (∃ t, 159360 ≤ t ∧ t < 343680 ∧ a = twin t 0) ∨ ∃ n < 163464, a = free n
/-- The products that the engine opens, rising: the squares of the sources. -/
def shown : List ℕ := (List.range' (16384 * 95) (16384 * 108)).filter fun x => ∃ a, Source a ∧ x = prod a a
/-- The other products of the pairs that go to party i of n. -/
def hidden (i n : ℕ) : List ℕ := (List.range' (16384 * 95) (16384 * 108)).filter fun a => (a / 16384 - 95) % n = i ∧ a ∉ shown

/-- The code's layout has these ciphertexts, pairs and opened products, and three tosses. -/
structure LaidOut (L : layout.Layout) : Prop where
  ciphertexts : L.ciphertexts.val = 95
  pairs : L.pairs.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = pairs
  shown : (L.shown.val.flatMap fun r => List.range' r.start.val (r.end.val - r.start.val)) = shown
  tosses : L.tosses.val = 3
end Refine.GraupelKeygen.Layout
