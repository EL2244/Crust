import NistP.Models.P384Adx.CombDigits
import NistP.Scalar.CombData.P384AdxBase
import NistP.Scalar.CombData.P384AdxBaseLarge

/-!
# P-384 with 64-bit multiplications: the additions of the two combs

The schedules are written as functions of the teeth and are those that the verified checker has accepted.
-/
namespace NistP.Models.P384Adx
open NistP.Sched

def Teeth.table (s : Teeth) : Table := combTable s.first s.spacing s.low

def look (teeth : Nat → Teeth) (j e : Nat) : Step := .look e ((teeth e).top j) ((teeth e).lows j)

/-- Column `j` after the accumulator in register `b`. -/
def columnSteps (teeth : Nat → Teeth) (b j : Nat) : List Step :=
  (List.range 4).map (look teeth j) ++ [.add (b + 1) (b + 2), .add (b + 3) (b + 4), .col b (b + 5) (b + 6)]

def scheduleSmall : Schedule where
  tables := (List.range 4).map fun e => (small e).table
  steps := look small 13 3 :: (List.range 13).flatMap fun i => columnSteps small (7 * i) (12 - i)
  out := 91

def scheduleLarge : Schedule where
  tables := (List.range 4).map fun e => (large e).table
  steps := (List.range 4).map (look large 11) ++ [.add 0 1, .add 2 3, .add 4 5] ++
    (List.range 11).flatMap fun i => columnSteps large (6 + 7 * i) (10 - i)
  out := 83

theorem scheduleSmall_certified : Certified scheduleSmall params384.n (.odd 384) 1 1 [] :=
  (by decide +kernel : p384_adx_base = scheduleSmall) ▸ p384_adx_base.certified

theorem scheduleLarge_certified : Certified scheduleLarge params384.n (.odd 384) 1 1 [] :=
  (by decide +kernel : p384_adx_base_large = scheduleLarge) ▸ p384_adx_base_large.certified

end NistP.Models.P384Adx
