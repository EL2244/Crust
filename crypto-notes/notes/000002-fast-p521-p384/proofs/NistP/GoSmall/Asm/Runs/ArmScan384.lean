import NistP.GoSmall.Asm.Eval
import NistP.GoSmall.Check.ArmScan
/-! # The checks of scan384 -/
namespace NistP.GoSmall.Asm.Runs
open Isa Arm
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

noncomputable def scan384 : Scanning := value% (Scanning.find armv8 "Lgo_scan384" 8)
theorem scan384_at : armv8.labels.lookup "Lgo_scan384" = some scan384.entry ∧ scan384.L = 8 := by decide +kernel
theorem scan384_small : scan384.small armv8 = true := by kernel_decide
theorem scan384_index : scan384.indexOk armv8 = true := by kernel_decide
theorem scan384_group : scan384.groupOk armv8 = true := by kernel_decide

end NistP.GoSmall.Asm.Runs
