import Processor.Stmt
import Calls.Solvers
import Calls.Num
/-! The games on machine code. With each command the adversary names the binary (one of a family B) and the calling program that
make the call. -/
namespace Threshold.Processor
open Skel Classical
open E2E (Y)

/-- 1 if the calling program does not keep its rules or an input has more than 2^31 bytes. -/
noncomputable def unfit {ε : Type} (B : Binary ε) (code : ε → Lang.Proc) (H : Caller ε) (l : List Octets) : Nat :=
  if H.Ok B code ∧ l.all (·.length ≤ 2 ^ 31) then 0 else 1
/-- The chance that A wins the game with these steps, start and test, over lazily drawn oracles. -/
noncomputable def wins {C R W F : Type} (step : W → C → Orc (R × W)) (w : W) (won : F → W → Orc Bool) (A : Prog C R F) : Rat :=
  (((A.via step w).bind fun r => won r.1 r.2).run (lazy (MM.univ Y)) []).Pr (·.1)

end Threshold.Processor
