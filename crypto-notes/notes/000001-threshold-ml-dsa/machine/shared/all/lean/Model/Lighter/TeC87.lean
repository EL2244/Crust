import Model.Lighter.TeCert
/-! Kernel checks of the side of the test, row 87. -/
set_option maxRecDepth 100000
namespace Lighter.Te
theorem fit87 : Fit row87 c87 num87 p87 u87 := by decide +kernel
theorem v1_87 : V1 c87 = true := by decide +kernel
theorem v2_87 : V2 c87 = true := by decide +kernel
theorem v3_87 : V3 c87 = true := by decide +kernel
end Lighter.Te
