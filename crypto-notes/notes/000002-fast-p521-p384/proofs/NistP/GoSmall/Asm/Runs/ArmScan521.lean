import NistP.GoSmall.Asm.Eval
import NistP.GoSmall.Check.ArmScan
/-! # The checks of scan521 -/
namespace NistP.GoSmall.Asm.Runs
open Isa Arm
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def scan521 : Scanning := value% (Scanning.find armv8 "Lgo_scan521" 9)
theorem scan521_at : armv8.labels.lookup "Lgo_scan521" = some scan521.entry ∧ scan521.L = 9 := by decide +kernel
theorem scan521_small : scan521.small armv8 = true := by kernel_decide
theorem scan521_index : scan521.indexOk armv8 = true := by kernel_decide
theorem scan521_group : scan521.groupOk armv8 = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
