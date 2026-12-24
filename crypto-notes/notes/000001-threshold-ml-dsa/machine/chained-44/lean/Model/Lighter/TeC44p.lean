import Model.Lighter.TeCert44p
/-! Kernel checks of the side of the test, row 44p. -/
set_option maxRecDepth 100000
namespace Lighter.Te
theorem fit44p : Fit row44p c44p num44p p44p u44p := by decide +kernel
theorem v1_44p : V1 c44p = true := by decide +kernel
theorem v2_44p : V2 c44p = true := by decide +kernel
theorem v3_44p : V3 c44p = true := by decide +kernel
end Lighter.Te
