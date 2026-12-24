import Aggregate.Outer.Statement.Keccak
import Forms.Keccak
/-! The steps of Keccak-p over a commutative ring, the form in which the layers are proved. Over the field with two
elements six rounds are a half. -/

open Finset

namespace Aggregate.Iop.Keccak

section
variable {R : Type} [CommRing R]

/-- The theta step of FIPS 202, Algorithm 1. It adds to each bit the parity of column x - 1 at bit z and the parity of
column x + 1 at bit z - 1. -/
def theta (A : State R) : State R := fun x y z =>
  A x y z + ∑ y', A (x - 1) y' z + ∑ y', A (x + 1) y' (z - 1)

/-- The rho step of FIPS 202, Algorithm 2. It rotates lane (x, y) by `RHO x y`, so that output bit z is input bit z - `RHO
x y`. -/
def rhoStep (A : State R) : State R := fun x y z => A x y (z - RHO x y)

/-- The pi step of FIPS 202, Algorithm 3. The output lane at (x, y) is the input lane at (x + 3 y, x). -/
def piStep (A : State R) : State R := fun x y z => A (x + 3 * y) x z

/-- The chi step of FIPS 202, Algorithm 4. It adds (A(x + 1) + 1) A(x + 2) to each bit of row y. -/
def chi (A : State R) : State R := fun x y z => A x y z + (A (x + 1) y z + 1) * A (x + 2) y z

/-- The iota step of FIPS 202, Algorithm 6. It adds the bits of the constant `rc` to lane (0, 0). -/
def iota (rc : ℕ) (A : State R) : State R := fun x y z =>
  A x y z + if x = 0 ∧ y = 0 then bitOf rc z else 0

/-- The state after the first `i` rounds of half `j`, started from `A`. Half 0 covers rounds 12 to 17 and half 1 covers
rounds 18 to 23. Each round applies theta, rho, pi, chi and then iota. -/
def run (j : ℕ) (A : State R) : ℕ → State R
  | 0 => A
  | i + 1 => iota (rc j i) (chi (piStep (rhoStep (theta (run j A i)))))

end

open Standards Standards.Fips202 in
theorem half_form {j : ℕ} (hj : j < 2) (A : State (ZMod 2)) : half j A = run j A 6 := by
  have add : ∀ a b : ZMod 2, decide (a + b = 1) = (decide (a = 1) ^^ decide (b = 1)) := by decide
  have five : ∀ x y : Fin 5, (x - 1 : ℤ) mod 5 = x - 1 ∧ (x + 1 : ℤ) mod 5 = x + 1 ∧ (x + 2 : ℤ) mod 5 = x + 2 ∧
    (x + 3 * y : ℤ) mod 5 = x + 3 * y := by decide
  have one : ∀ z : Fin 64, (z - 1 : ℤ) mod w 1600 = z - 1 := by decide
  have off : ∀ (x y : Fin 5) (z : Fin 64), (z - offset x y : ℤ) mod w 1600 = z - RHO x y := by decide +kernel
  have c : ∀ j < 2, ∀ i < 6, ∀ z : Fin 64, (rc j i).testBit z = Fips202.RC 1600 (12 + 6 * j + i : ℕ) z := by decide +kernel
  let bits (A : State (ZMod 2)) : StateArray 1600 := array fun x y z => A x y z = 1
  have θ (A) : bits (theta A) = θ (bits A) := StateArray.ext fun x y z => by
    simp only [bits, Fips202.θ, get_array, theta, five x y, Fin.sum_univ_five, add, Bool.xor_assoc]
    rw [one]
  have ρ (A) : bits (rhoStep A) = ρ (bits A) := StateArray.ext fun x y z => by
    rw [get_ρ, get_array, get_array, off]; rfl
  have π (A) : bits (piStep A) = π (bits A) := StateArray.ext fun x y z => by
    simp only [bits, Fips202.π, get_array, piStep, five x y]; rfl
  have χ (A) : bits (chi A) = χ (bits A) := StateArray.ext fun x y z => by
    have e : ∀ a b c : ZMod 2, decide (a + (b + 1) * c = 1) =
      (decide (a = 1) ^^ ((decide (b = 1) ^^ true) && decide (c = 1))) := by decide
    simp only [bits, Fips202.χ, get_array, chi, five x y, bit_one]
    exact e ..
  have ι (A) (i) (hi : i < 6) : bits (iota (rc j i) A) = ι (bits A) (12 + 6 * j + i : ℕ) := StateArray.ext fun x y z => by
    rw [get_ι, get_array, get_array, ← c j hj i hi, iota]
    split
    · rw [add, bitOf]; cases (rc j i).testBit z <;> rfl
    · rw [add_zero]
  have r (i) (hi : i ≤ 6) : (List.range i).foldl (fun B i => Rnd B (12 + 6 * j + i : ℕ)) (bits A) = bits (run j A i) := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.range_succ, List.foldl_append, ih (by omega), run, ι _ i (by omega), χ, π, ρ, θ]; rfl
  funext x y z
  delta half; rewrite [Seal.wrap_eq]
  refine (congrArg (fun B : StateArray 1600 => if B[x][y][z] then (1 : ZMod 2) else 0) (r 6 le_rfl)).trans ?_
  have e : ∀ a : ZMod 2, (if decide (a = 1) then (1 : ZMod 2) else 0) = a := by decide
  exact (congrArg (fun b : Bool => if b then (1 : ZMod 2) else 0) (get_array ..)).trans (e _)

theorem half_zero : half 0 = (run 0 · 6) := funext (half_form (by decide))
theorem half_one : half 1 = (run 1 · 6) := funext (half_form (by decide))

end Aggregate.Iop.Keccak
