import StepsChained.Join
import Steps.Callee
import Steps.KeptAll
import MoulinBinary.End
/-! The end theorems for all programs that follow the relation: x86-64 and AArch64. -/
namespace Threshold.Moulin.Free
open Processor Processor.Free On

theorem of_holds {ε : Type} {B : Binary ε} {code bare F} (h : HoldsAll B code bare F) : EndsAll B code bare F :=
  ⟨endsInPlace h.1, endsSteady h.1 h.2.1, h.2.2⟩
/-- **At a valid layout, on inputs on which the program does not fault, the call ends**, carries out the program in constant time and
leaves free registers, stack and workspace at zero. -/
theorem carried (i : Bool) : EndsAll (moulin JCode.entry i) JCode.entry (· = .make) (shows JCode.entry i) := of_holds (On.carried i)
theorem asm_carried (i : Bool) :
    EndsAll (moulin (fun _ : Unit => JCode.j_asm) i) (fun _ => JCode.j_asm) (fun _ => True) (shows (fun _ => JCode.j_asm) i) :=
  of_holds (On.asm_carried i)
theorem shown (i : Bool) : EndsShown (moulin JCode.entry i) JCode.entry (· = .make) (shows JCode.entry i) :=
  endsShown (On.carried i).1 (On.shown i)

variable {X : Callee Bool Entry} (hX : Plays (moulin JCode.entry) JCode.entry X)
include hX
/-- **The bounds of the signer**, with its reductions. -/
theorem secure : Secure (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduce (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => secure_on hX (fun i => (On.carried i).1) h.1 tidy
theorem secureQ : SecureQ (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceQ (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => secure_onQ hX (fun i => (On.carried i).1) h.1 tidy
theorem secureT : SecureT (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceT (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => secure_onT hX (fun i => (On.carried i).1) h.1 tidy
theorem secureTQ : SecureTQ (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceTQ (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => secure_onTQ hX (fun i => (On.carried i).1) h.1 tidy
theorem sure : Sure (moulin JCode.entry) JCode.entry (machineBy JCode.entry X) (On.reduceS (shows JCode.entry) JCode.entry fits) :=
  refines.elim fun _ h => sure_on hX (fun i => (On.carried i).1) h.1 tidy

end Threshold.Moulin.Free
