import Model.Lighter.Block
/-! The bound for one block of the packed row at order 1025. -/
namespace Lighter
theorem blockA65p : row65p.Block 1024 (7 / (10 * 2 ^ 257)) (1 + 2849 / (10 * 2 ^ 59)) (row65p.sim p65p) :=
  block_of ok65p wide65p fits65p cuts65p poly65p test65p 1023 (by decide) (by decide +kernel) (by decide +kernel)
end Lighter
