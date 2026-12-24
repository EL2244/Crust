import Model.Lighter.Block
import Model.Lighter.Poly44p
import Model.Lighter.Test44p
import Model.Lighter.Smooth
/-! The bound for one block at order 1025, and smoothness for this row. -/
namespace Lighter
theorem blockA44p : row44p.Block 1024 (7 / (10 * 2 ^ 193)) (1 + 2160 / (10 * 2 ^ 59)) (row44p.sim p44p) :=
  block_of ok44p wide44p fits44p cuts44p poly44p test44p 1023 (by decide) (by decide +kernel) (by decide +kernel)
theorem flat44p : row44p.Flat (level44.bad 14000 5000) :=
  Sm2.flat_of wide44p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end Lighter
