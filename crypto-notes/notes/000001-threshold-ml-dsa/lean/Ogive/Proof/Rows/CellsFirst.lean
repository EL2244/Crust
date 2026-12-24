import Ogive.Proof.Rows.CellsWalk
/-! # The tables of the lines 1 to 6, checked -/
namespace Ogive.Ints.Normal
theorem checks_0 : checks 0 3 = true := by decide +kernel
theorem checks_3 : checks 3 3 = true := by decide +kernel
end Ogive.Ints.Normal
