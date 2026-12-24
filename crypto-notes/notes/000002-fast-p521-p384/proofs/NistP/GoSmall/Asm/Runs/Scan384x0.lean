import NistP.GoSmall.Asm.Runs.Scanners
/-! # The checks of scan384 -/
namespace NistP.GoSmall.Asm.Runs
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem counts384x0 : scanner384.countsOk ifma 1 16 = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
