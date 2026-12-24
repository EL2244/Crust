import CoordinatorBinary.Bin.PhaseCoordX64
import CoordinatorBinary.Bin.PhaseCoordA64
import MoulinBinary.Time
import Processor.Image
/-! The binaries of the coordinator (false: x86-64, true: AArch64), and what holds of them. -/
namespace Threshold.Processor
variable {ε : Type}
def phaseCoord (code : ε → Lang.Proc) : Bool → Binary ε
  | false => written Machine.x64 PhaseCoordX64.parts PhaseCoordX64.stack PhaseCoordX64.hooks PhaseCoordX64.entries code
  | true => written Machine.a64 PhaseCoordA64.parts PhaseCoordA64.stack PhaseCoordA64.hooks PhaseCoordA64.entries code
/-- As HoldsAll, without the claim on time: all data are public. -/
def Carries (B : Binary ε) (code : ε → Lang.Proc) : Prop :=
  (∃ F, InPlace B code (fun _ => False) F) ∧ (∃ H : Caller ε, H.Ok B code) ∧ Served B code
end Threshold.Processor
