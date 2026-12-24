import NistP.GoSmall.Asm.Runs.Scanners
/-! # The checks of scan521 -/
namespace NistP.GoSmall.Asm.Runs
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem counts521x1 : scanner521.countsOk ifma 17 16 = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
