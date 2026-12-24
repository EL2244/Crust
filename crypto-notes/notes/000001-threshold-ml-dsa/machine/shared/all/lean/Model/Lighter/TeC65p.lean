import Model.Lighter.TeCert
/-! Kernel checks of the side of the test, row 65p. -/
set_option maxRecDepth 100000
namespace Lighter.Te
theorem fit65p : Fit row65p c65p num65p p65p u65p := by decide +kernel
theorem v1_65p : V1 c65p = true := by decide +kernel
theorem v2_65p : V2 c65p = true := by decide +kernel
theorem v3_65p : V3 c65p = true := by decide +kernel
end Lighter.Te
