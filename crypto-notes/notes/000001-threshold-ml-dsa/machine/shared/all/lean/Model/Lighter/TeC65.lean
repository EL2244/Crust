import Model.Lighter.TeCert
/-! Kernel checks of the side of the test, row 65. -/
set_option maxRecDepth 100000
namespace Lighter.Te
theorem fit65 : Fit row65 c65 num65 p65 u65 := by decide +kernel
theorem v1_65 : V1 c65 = true := by decide +kernel
theorem v2_65 : V2 c65 = true := by decide +kernel
theorem v3_65 : V3 c65 = true := by decide +kernel
end Lighter.Te
