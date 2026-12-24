import OperatorBounds
/-! A cell of 256-bit values. -/
open Finset
namespace Kit

/-- The parity of all bits gives a cell for every set L of values. For one value the density is 2⁻²⁵⁶, and one query takes
the empty cell to that value with this probability. -/
theorem cell_256 : let χ := fun y : Fin 256 → ZMod 2 => decide (∑ i, 1 * y i = 1)
    (∀ L, Cell (cφ _) (cbot _) (cO χ) (cL L)) ∧
    ∀ y, ‖cL {y} (S (cφ _ - cbot _) (cO χ (S (cφ _ - cbot _) (cbot _))))‖ ^ 2 = 1 / 2 ^ 256 := by
  have h := cell_bits (n := 256) (fun _ => 1) fun e => one_ne_zero (congrFun e 0)
  refine ⟨h, fun y => ?_⟩
  rw [(h {y}).empty_enters, density]
  norm_num

end Kit
#print axioms Kit.cell_256
