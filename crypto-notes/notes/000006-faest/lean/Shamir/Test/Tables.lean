import Shamir.Spec.Polynomials
/-! The tables of `shamir n` are those that the crate tf-shamir computes. A test of the crate compares its own with the same file. -/
namespace Faest.Shamir.Test
open List (finRange range)

def number (bits : List Bool) : String := toString (bits.foldr (fun b acc => 2 * acc + b.toNat) 0)

/-- The entries of a table for the members in l, one member after the other. -/
def row {n ν : Nat} (l : List (Fin n)) (c : Table n ν) : List Bool := l.flatMap fun j => (finRange ν).map (c j)

def tables (m : Nat) : String :=
  let n := m + 1
  let S := shamir n
  let all := finRange n
  let planes := finRange S.ν
  let Q := S.court (Fin.last m)
  let (first, others) := all.partition (·.val ≤ S.d)
  String.join <| [
    ("unit", all.map fun i => planes.map (S.unit i)),
    ("court", all.map fun i => planes.map (S.one Q i)),
    ("dealing", (all.filter Q).flatMap fun i => planes.map fun p => row (all.filter (!Q ·)) (S.fill Q i p) ++ [S.one Q i p]),
    ("packing", all.flatMap fun i => planes.map fun q => planes.flatMap fun p => planes.map (S.pack i q · p)),
    ("interpolation", (others.flatMap fun j => planes.map fun q => row (finRange _) (S.extend j q)) ++ planes.map fun k => row first (S.unpack k)),
    ("extraction", (range S.batch).map fun a => row others (S.mix a))].map fun (name, rows) =>
      s!"{n} {name}: {", ".intercalate (rows.map number)}\n"

#guard String.join ([2, 4, 8, 20].map tables) = include_str "../../../potluck/rust/crates/tf-shamir/tests/tables.txt"

/-- The crate leaves the first d + 1 dealers and parts unchanged, and tests a degree by interpolating from the first d + 1 shares. -/
def systematic (n : Nat) : Bool :=
  let S := shamir n
  let first := (finRange n).filter (·.val ≤ S.d)
  let unitRow (a : Nat) := (range S.batch).map (· == a)
  ((range S.batch).all fun a => row first (S.mix a) == unitRow a) &&
  (first.all fun j => (finRange S.ν).all fun q => row (finRange _) (S.extend j q) == unitRow (j * S.ν + q)) &&
  (S.degree.drop S.batch).map (row first) ==
    ((finRange n).drop (S.d + 1)).flatMap fun j => (finRange S.ν).map fun q => row (finRange _) (S.extend j q)

#guard [3, 5, 9, 21].all systematic

end Faest.Shamir.Test
