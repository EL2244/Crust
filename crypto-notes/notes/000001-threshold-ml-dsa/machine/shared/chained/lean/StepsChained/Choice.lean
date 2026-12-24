import Steps.SameLaw
import StepsChained.Stmt
/-! The choice of the program for a call does not change the chance of a win. -/
namespace Threshold.Moulin.Free
open Skel Processor

variable {ι : Type} {B : ι → Binary Entry} {code : Entry → Lang.Proc} {X : Callee ι Entry} (p : Plays B code X) (s : Strict B code X)
include p s
/-- **The static game on a strict program that plays the binaries, under each test.** -/
theorem choice {F : Type} (W w) (won : F → World Lang.Store → Orc Bool) (A : Prog (CmdOn ι) Ans F) :
    Processor.wins (fun w c => step (machineBy code X c.2) W w c.1) w won A = Processor.wins (fun w c => step (machine B code c.2) W w c.1) w won A :=
  SameLaw.wins (fun _ _ => step_sameLaw (machine B code _) (fun _ _ _ => (chosen_sameLaw p s ..).map _) ..) (fun _ _ => .refl _) ..
end Threshold.Moulin.Free
