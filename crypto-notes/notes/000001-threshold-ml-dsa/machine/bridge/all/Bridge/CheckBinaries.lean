import Bridge.Proof.Bounds
import Moulin.End
import MoulinBinary.End
/-! The bounds on the program and on the binaries in the common game. -/
namespace Bridge.Check
open Threshold Threshold.Moulin Skel Processor
variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)

theorem binaries : Family (codeMachine code) (machine B code) := family_binaries B code
theorem verifier (k M s : Bytes) : Whole (Fips.verify k M s) := whole_verify k M s
theorem sameGame (M : ι × Caller Entry → Machine XQ Lang.Store) (W v) (A : Prog (CmdOn ι) Ans Forgery) :
    Processor.wins (fun w c => step (M c.2) W w c.1) (start _) (fun o w => won (codeMachine code) W w v o) A =
      played (codeMachine code) M W v A := rfl
theorem program : ProgramBound JCode.entry reduction := program_bound secure
theorem binary [Inhabited (Bool × Caller Entry)] :
    BinaryBound (moulin JCode.entry) JCode.entry (On.reduce (On.shows JCode.entry) JCode.entry fits) := binary_bound On.secure

#print axioms Bridge.Check.binaries
#print axioms Bridge.Check.verifier
#print axioms Bridge.Check.sameGame
#print axioms Bridge.Check.program
#print axioms Bridge.Check.binary
#print axioms Bridge.unbarred

end Bridge.Check
