import Model.Lighter.TeCert87p
/-! Kernel checks of the side of the test, row 87p. -/
set_option maxRecDepth 100000
namespace Lighter.Te
theorem fit87p : Fit row87p c87p num87p p87p u87p := by decide +kernel
theorem v1_87p : V1 c87p = true := by decide +kernel
theorem v2_87p : V2 c87p = true := by decide +kernel
theorem v3_87p : V3 c87p = true := by decide +kernel
end Lighter.Te
