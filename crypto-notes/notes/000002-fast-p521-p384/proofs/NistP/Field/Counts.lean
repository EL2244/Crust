import NistP.Field.Towers
import NistP.Field.Tables521

/-!
# How many word products

The definitions of products are run on symbols: a factor is a linear form in the limbs, a sum of
products a formal combination of pairs of forms. The count is that of the different pairs, none with a zero factor.
-/
namespace NistP.Limbs

/-- A linear form in the limbs, by its value at `2^(16 i)` for variable `i` (the coefficients that occur are small, so the
value determines them). -/
structure Sym where
  val : Int
  deriving DecidableEq

/-- A formal sum of products of forms. -/
structure SymSum where
  terms : List (Int × Sym × Sym)

namespace Sym
def var (i : Nat) : Sym := ⟨2 ^ (16 * i)⟩
def zero : Sym := ⟨0⟩
instance : Add Sym := ⟨fun u v => ⟨u.val + v.val⟩⟩
instance : Sub Sym := ⟨fun u v => ⟨u.val - v.val⟩⟩
instance : HMul Int Sym Sym := ⟨fun c u => ⟨c * u.val⟩⟩
instance : HMul Sym Sym SymSum := ⟨fun u v => ⟨if u = zero ∨ v = zero then [] else [(1, u, v)]⟩⟩
instance : HMul Int SymSum SymSum := ⟨fun c s => ⟨s.terms.map fun t => (c * t.1, t.2)⟩⟩
instance : Add SymSum := ⟨fun s t => ⟨s.terms ++ t.terms⟩⟩
instance : Sub SymSum := ⟨fun s t => ⟨s.terms ++ ((-1 : Int) * t).terms⟩⟩
instance : OfNat SymSum 0 := ⟨⟨[]⟩⟩
/-- The limbs of the two factors. -/
def A (i : Nat) : Sym := var i
def B (i : Nat) : Sym := var (20 + i)
end Sym
open NistP.Limbs.Sym

/-- The number of different products in the columns `col 0 .. col (n - 1)`. -/
def products (n : Nat) (col : Nat → SymSum) : Nat :=
  ((List.range n).flatMap fun k => (col k).terms.map (·.2)).eraseDups.length

/-- STATUS: Products of two elements: schoolbook 81, 121, 324, 64 and 100; the three-way Toeplitz split of nine limbs 54, of eleven
88, of twelve 96, of eighteen 216; one two-way cut of eleven 96 (either side), two cuts 75; two levels 36 (nine limbs) and
72 (twelve); the symmetric product 45 and 66; the split by the index modulo 3, 54; the tower 162; Karatsuba on eight limbs 48. -/
theorem count_toeplitz :
    products 9 (wrapMul 2 9 A B) = 81 ∧ products 11 (wrapMul 2 11 A B) = 121 ∧
    products 18 (wrapMul 2 18 A B) = 324 ∧ products 15 (schoolMul 8 A B) = 64 ∧
    products 19 (schoolMul 10 A B) = 100 ∧
    products 9 (fun k => toep3 (wrapDiag 2 9 B) 3 A (k / 3) (k % 3 : ℕ)) = 54 ∧
    products 11 (fun k => toep3 (wrapDiag 2 11 B) 4 (padTo 11 zero A) (k / 4) (k % 4 : ℕ)) = 88 ∧
    products 12 (fun k => toep3 (wrapDiag 2 12 B) 4 A (k / 4) (k % 4 : ℕ)) = 96 ∧
    products 18 (fun k => toep3 (wrapDiag 2 18 B) 6 A (k / 6) (k % 6 : ℕ)) = 216 ∧
    products 11 (fun k => toep2 (wrapDiag 2 11 B) 6 (padTo 11 zero A) (k / 6) (k % 6 : ℕ)) = 96 ∧
    products 11 (oneCut zero A B) = 96 ∧ products 11 (twoCuts zero A B) = 75 ∧
    products 9 (cuts33 2 A B) = 36 ∧ products 12 (cuts32 2 A B) = 72 ∧
    products 9 (symMul 521 9 A B) = 45 ∧ products 11 (symMul 521 11 A B) = 66 ∧
    products 9 (fun k => mod3Mul 2 A B (k % 3) (k / 3)) = 54 ∧
    products 18 (fun k => tower18 2 A B (k % 3) (k / 3 % 2) (k / 6)) = 162 ∧
    products 15 (karaMul 1 4 A B) = 48 ∧ products 15 (karaMul (-1) 4 A B) = 48 := by
  decide +kernel

/-- STATUS: Squares: 45, 55, 66 and 171 products with each cross product once; 36 for nine limbs split by the index modulo 3,
56 for eleven as one limb and two blocks, 135 for eighteen as three squares of nine, 66 by windows. -/
theorem count_squares :
    products 9 (wrapSqr 2 9 A) = 45 ∧ products 19 (schoolSqr 10 A) = 55 ∧
    products 11 (mixSqr 521 11 A) = 66 ∧ products 18 (wrapSqr 2 18 A) = 171 ∧
    products 9 (fun k => mod3Sqr 2 A (k % 3) (k / 3)) = 36 ∧ products 11 (blockSqr11 2 A) = 56 ∧
    products 18 (evenOddSqr 2 9 A) = 135 ∧ products 11 (windowSqr 2 5 A) = 66 := by
  decide +kernel

end NistP.Limbs
