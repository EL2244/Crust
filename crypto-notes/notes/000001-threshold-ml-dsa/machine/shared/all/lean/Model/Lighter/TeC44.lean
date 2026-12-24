import Model.Lighter.TeCert
/-! Kernel checks of the side of the test, row 44. -/
set_option maxRecDepth 100000
namespace Lighter.Te
theorem fit44 : Fit row44 c44 num44 p44 u44 := by decide +kernel
theorem v1_44 : V1 c44 = true := by decide +kernel
theorem v2_44 : V2 c44 = true := by decide +kernel
theorem v3_44 : V3 c44 = true := by decide +kernel
end Lighter.Te
