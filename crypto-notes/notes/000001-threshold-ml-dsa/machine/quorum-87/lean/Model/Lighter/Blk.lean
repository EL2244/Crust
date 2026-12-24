import Model.Lighter.Block
import Model.Lighter.Poly87p
import Model.Lighter.Test87p
import Model.Lighter.Smooth
/-! The bound for one block at order 1537, and smoothness for this row. -/
namespace Lighter
theorem blockA87p : row87p.Block 1536 (7 / (10 * 2 ^ 321)) (1 + 2725 / (10 * 2 ^ 59)) (row87p.sim p87p) :=
  block_of ok87p wide87p fits87p cuts87p poly87p test87p 1535 (by decide) (by decide +kernel) (by decide +kernel)
theorem flat87p : row87p.Flat (level87.bad 69000 7000) :=
  Sm2.flat_of wide87p (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
end Lighter
