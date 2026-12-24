import Graupel.Proof.HeadDefs
import Graupel.Proof.HeadPoly
open Graupel.Rejection
namespace Graupel.Proof.Head.Cells
open Finset

def plainL : List ℚ := (List.range 11).map fun j => co gam j / j.factorial
def prodL : ℕ → List ℚ
  | 0 => [1]
  | j + 1 => smul (1 / (j + 1)) (add (0 :: prodL j) (smul ((j + 1) / natUnits) (prodL j)))
def risingL : ℕ → List ℚ
  | 0 => []
  | j + 1 => add (risingL j) (smul (co gam j) (prodL j))

theorem plain_eq (x : ℝ) : plain x = ev plainL x := by
  rw [plainL, ev_range]; exact sum_congr rfl fun j _ => by push_cast; ring
theorem slope_eq (x : ℝ) : slope x = ev (dv plainL) x := by
  have e : dv plainL = (List.range 11).map fun j => co gam (j + 1) / j.factorial := by decide +kernel
  have z : co gam (10 + 1) = 0 := by decide +kernel
  rw [e, ev_range, sum_range_succ, z]; simp only [zero_div, Rat.cast_zero, zero_mul, add_zero]
  exact sum_congr rfl fun j _ => by push_cast; ring
theorem prod_eq (j : ℕ) (x : ℝ) :
    ev (prodL j) x = ∏ i ∈ range j, (x + ((i : ℝ) + 1) / natScale) / ((i : ℝ) + 1) := by
  induction j with
  | zero => simp [prodL]
  | succ j ih => rw [prodL, ev_smul, ev_add, ev_cons, ev_smul, prod_range_succ, ih]; push_cast; ring
theorem rising_eq (x : ℝ) : rising x = ev (risingL 11) x := by
  unfold rising
  generalize 11 = n
  induction n with
  | zero => simp [risingL]
  | succ n ih => rw [risingL, ev_add, ev_smul, sum_range_succ, ih, prod_eq]

end Graupel.Proof.Head.Cells
