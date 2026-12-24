import Aggregate.Circuit.Statement.Keccak
import Forms.Keccak
/-! The steps of Keccak-f[1600] bit by bit, and the 24 rounds under the constants `RC`. -/

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Zerocheck
open Standards Standards.Fips202

/-- The parity of column `x` at bit `z`: the XOR of the five bits `A x y z` for `y` from 0 to 4. -/
def colPar (A : St) (x : Fin 5) (z : Fin 64) : Bool :=
  A x 0 z ^^ (A x 1 z ^^ (A x 2 z ^^ (A x 3 z ^^ A x 4 z)))

/-- The rotation offsets of the step rho, reduced mod 64. The table is indexed by row first, so `rhoOff y x` is the offset
of the lane at column `x` and row `y`. -/
def rhoOff : Fin 5 → Fin 5 → Fin 64 :=
  ![![0, 1, 62, 28, 27], ![36, 44, 6, 55, 20], ![3, 10, 43, 25, 39], ![41, 45, 15, 21, 8],
    ![18, 2, 61, 56, 14]]

theorem mod_five : ∀ x y : Fin 5, (x - 1 : ℤ) mod 5 = x - 1 ∧ (x + 1 : ℤ) mod 5 = x + 1 ∧ (x + 2 : ℤ) mod 5 = x + 2 ∧
    (x + 3 * y : ℤ) mod 5 = x + 3 * y := by decide

theorem theta_form (A : St) : theta A = fun x y z => A x y z ^^ (colPar A (x - 1) z ^^ colPar A (x + 1) (z - 1)) := by
  have e : ∀ z : Fin 64, (z - 1 : ℤ) mod w 1600 = z - 1 := by decide
  funext x y z
  delta theta onArray; rewrite [Seal.wrap_eq]
  refine (get_array ..).trans ?_
  simp only [get_array, mod_five x y, colPar, Bool.xor_assoc]
  erw [e]

theorem rho_form (A : St) : rho A = fun x y z => A x y (z - rhoOff y x) := by
  have e : ∀ (x y : Fin 5) (z : Fin 64), (z - offset x y : ℤ) mod w 1600 = z - rhoOff y x := by decide +kernel
  funext x y z
  delta rho onArray; rewrite [Seal.wrap_eq]
  exact (get_ρ ..).trans ((get_array ..).trans (congrArg _ (e x y z)))

theorem piStep_form (A : St) : piStep A = fun x y z => A (x + 3 * y) x z := by
  funext x y z
  delta piStep onArray; rewrite [Seal.wrap_eq]
  refine (get_array ..).trans ?_
  simp only [get_array, mod_five x y]

theorem chiStep_form (A : St) : chiStep A = fun x y z => A x y z ^^ (!A (x + 1) y z && A (x + 2) y z) := by
  funext x y z
  delta chiStep onArray; rewrite [Seal.wrap_eq]
  refine (get_array ..).trans ?_
  simp only [get_array, mod_five x y, bit_one, Bool.xor_true]

attribute [eqns theta_form] theta
attribute [eqns rho_form] rho
attribute [eqns piStep_form] piStep
attribute [eqns chiStep_form] chiStep

/-- The full permutation Keccak-f[1600]. It applies `rnd` with each of the 24 constants of `RC` in order, starting from
the state `A`. -/
def keccakF (A : St) : St := RC.foldl rnd A

/-- A round under entry `i` of `RC` is round `i` of FIPS 202. -/
theorem rnd_eq (A : St) {i : ℕ} (hi : i < 24) : rnd A (RC.getD i 0) = onArray (Rnd · i) A := by
  have s (f g) (A : St) : onArray f (onArray g A) = onArray (f ∘ g) A :=
    congrArg (fun B (x y : Fin 5) (z : Fin 64) => (f B)[x][y][z]) (StateArray.ext fun x y z => get_array ..)
  have c : ∀ i < 24, ∀ z : Fin 64, (RC.getD i 0).getLsbD z = Fips202.RC 1600 i z := by decide +kernel
  have e (A : St) : iota (RC.getD i 0) A = onArray (ι · i) A := by
    funext x y z
    refine .symm ((get_ι ..).trans ?_)
    simp only [get_array, iota, rcBit, c i hi]
    split <;> simp [*]
  delta rnd lin chiStep piStep rho theta
  simp only [Seal.wrap_eq]
  rw [e, s, s, s, s]; rfl

end Aggregate.Circuit.Rounds.Zerocheck
