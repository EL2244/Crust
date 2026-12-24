import NistP.Cores.P384Ifma256.Model.Chains
import NistP.Cores.P384Ifma256.Model.SchedBase
import NistP.Cores.P384Ifma256.Model.SchedMul
import NistP.Cores.P384Ifma256.Model.SchedLarge
import NistP.OverScript.Check
/-!
# The routines on field elements

The table lookups are those of the layouts; everything else is a chain of the programs of `Prog.lean`.
-/
namespace NistP.P384Ifma256
open Sched OverScript

variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- The signs of the 384 digits of the odd one of `k` and `n - k`. -/
def signs (k : Nat) : Nat := signBits 384 (makeOdd params384.n k).1

def flag (b : Bool) : R := ((if b then 1 else 0 : Int) : R)

/-- `[k]G` as (X, Y, ZZ, ZZZ); `Tx m i`, `Ty m i` are the coordinates of entry `i` of table `m`. -/
def coreBaseF (Tx Ty : Nat → Nat → R) (k : Nat) : List R :=
  baseFinish.eval (baseChain.eval (picks Tx Ty (signs k) p384_ifma256_base_signed.steps) ++ [flag (k % 2 == 0)])

/-- `[k]G` as (X, Y, Z) by the large table; the signs are those of `signs k + 8` or `signs k - 8`. -/
def coreLargeF (Tx Ty : Nat → Nat → R) (k : Nat) : List R :=
  largeFinish.eval (largeChain.eval (picks Tx Ty ((Recoding.triple 384 3).x params384.n k) p384_ifma256_large_signed.steps) ++
    [flag (k % 2 == 1)])

/-- The one odd scalar whose last addition is a doubling. -/
def K0 : Nat := params384.n - (6 + 6 * 2 ^ 96 + 30 * 2 ^ 192 + 30 * 2 ^ 288)

/-- `[k](x, y)` as (X, Y, Z). -/
def coreMulF (k : Nat) (x y : R) : List R :=
  let T := tableChain.eval [x, y]
  let picked := picks (fun j i => T.getD (16 * j + i) ((0 : Int) : R)) (fun j i => T.getD (16 * j + 8 + i) ((0 : Int) : R))
    (signs k) p384_ifma256_mul_signed.steps
  mulFinish.eval (hornerChain.eval (picked ++ T.drop 64) ++
    [flag ((makeOdd params384.n k).1 == K0), flag (k % 2 == 1)])

end NistP.P384Ifma256
