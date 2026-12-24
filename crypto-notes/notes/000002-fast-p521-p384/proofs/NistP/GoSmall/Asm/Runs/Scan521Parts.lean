import NistP.GoSmall.Asm.Runs.Scanners
/-! # The checks of scan521 -/
namespace NistP.GoSmall.Asm.Runs
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem parts521 : scanner521.fnsOk ifma = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
