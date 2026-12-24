import NistP.Models.Common.Words

/-! # Tables of points that are read by address: one entry after the other -/
namespace NistP.Models.Vartime
open Isa NistP.Word

/-- Tables of 128 entries `(x, y)`, six words a coordinate. -/
def wordTables (ws : List W) (n : Nat) : List (List (Int × Int)) :=
  (rows 1536 n ws).map fun t => (rows 12 128 t).map fun r => ((packWords (r.take 6) : Nat), (packWords (r.drop 6) : Nat))

/-- The size of a double, times `2 ^ 1075` (for a word that is not zero or subnormal). -/
def scaled (w : W) : Nat := (2 ^ 52 + w.toNat % 2 ^ 52) <<< (w.toNat >>> 52 % 2048)

/-- The word is a double whose value is an integer other than zero. -/
def isInteger (w : W) : Bool := scaled w % 2 ^ 1075 == 0 && w.toNat >>> 52 % 2048 < 2047

def integerOf (w : W) : Int := if w.toNat >>> 63 = 1 then -(scaled w >>> 1075 : Nat) else (scaled w >>> 1075 : Nat)

/-- Eight limbs of weight `2 ^ (48 i)`. -/
def limbsOf : List W → Int
  | [] => 0
  | w :: r => integerOf w + 2 ^ 48 * limbsOf r

/-- Tables of 128 entries `(x, y)`, eight double-precision floats a coordinate. -/
def doubleTables (ws : List W) (n : Nat) : List (List (Int × Int)) :=
  (rows 2048 n ws).map fun t => (rows 16 128 t).map fun r => (limbsOf (r.take 8), limbsOf (r.drop 8))

def plain : Scale := ⟨1, 0, 1, 0⟩

def entryAt (ls : List (List (ℤ × ℤ))) (t i : ℕ) : P384.F × P384.F := (tabX plain ls t i, tabY plain ls t i)

end NistP.Models.Vartime
