import Sylvanite.Spec.Sample
import Meta.Num
/-! Integer facts about the base sampler tables, checked by the kernel. -/
namespace Sylvanite.Sample
open Sylvanite.Spec.Sample

/-- How many values below `M` a sorted table `T` can send to magnitude `j`. -/
def gap (T : List Nat) (M j : Nat) : Nat := (T ++ [M]).getD j 0 - (0 :: T).getD j 0

/-- An upper bound on 2^200 (2045/2048)^(j²). -/
def weightUp (j : Nat) : Nat := 2045 ^ (j * j) * 2 ^ 200 / 2048 ^ (j * j) + 1

/-- An upper bound on 2^200 times the total weight of ℤ. -/
def totalUp : Nat := 74390808263780648914619174218663231614397075384097692854328085

/-- 2^159 times a bound on the probability of each of `j` and `-j`. -/
def massUp (j : Nat) : Nat :=
  (if j = 0 then 2 else 1) *
    ((if j < 96 then gap fastTable (2 ^ 31) j else 0) * 2 ^ 127 + 549 * gap slowTable (2 ^ 127) j)

theorem fast_length : fastTable.length = 96 := by decide +kernel
theorem slow_length : slowTable.length = 255 := by decide +kernel
theorem fast_sorted : fastTable.Pairwise (· ≤ ·) := by decide +kernel
theorem slow_sorted : slowTable.Pairwise (· ≤ ·) := by decide +kernel
/-- `T` covers the weights of -a, …, a and 2^72 for the tail. -/
def TotalOk (a T : Nat) : Prop :=
  ((List.range (a + 1)).map weightUp).sum + ((List.range a).map fun j => weightUp (j + 1)).sum
    + 2 ^ 72 ≤ T

/-- Two geometric tails from exponent `K` weigh at most 2^-128. -/
def TailOk (K : Nat) : Prop := 2 * 2048 * 2045 ^ K * 2 ^ 128 ≤ 3 * 2048 ^ K

instance (a T : Nat) : Decidable (TotalOk a T) := Nat.decLe _ _
instance (K : Nat) : Decidable (TailOk K) := Nat.decLe _ _

theorem total_check : TotalOk 255 totalUp := by decide +kernel
theorem tail_check : TailOk 65536 := by decide +kernel

theorem mass_check : ∀ j ∈ List.range 256,
    massUp j * totalUp * 2 ^ 130 * 2048 ^ (j * j) ≤ (2 ^ 130 + 1) * 2 ^ 359 * 2045 ^ (j * j) := by
  decide +kernel

end Sylvanite.Sample
