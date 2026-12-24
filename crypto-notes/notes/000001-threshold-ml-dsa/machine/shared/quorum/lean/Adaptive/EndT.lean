import Adaptive.TTop
import Adaptive.End
import Model.AC.Top
import Model.AC.Main
/-! The end theorem for the game with a clock, under adaptive corruption. -/
namespace Threshold.Moulin.Adaptive
open Skel E2E E2E.AG Spec

/-- The solvers, from the forger advTA behind the clock of the model. -/
noncomputable def reduceT (code : Entry → Lang.Proc) (room : Setup → E2E.Head → Nat → Nat → Prop) (W : Num → Com) (C : Clock)
    (A : AdvA (Timed XQ) Forgery) (z : Size) : RedA := redOf (simP K) simB W z (AC.clockedA C.model (advTA code room C W A))
theorem secureT_of {code room Rep} (hR : Refines code room Rep) (hB : Blind Rep) : SecureTA code (reduceT code room) :=
  boundsT_of hR hB (hopsA K) (hopsU K).count (AC.storeT (hopsU K) (AC.hopCalm K))
noncomputable def reductionT := reduceT JCode.entry fits
/-- **Unforgeability with a clock under adaptive corruption, on the program text.** -/
theorem secureT : SecureTA JCode.entry reductionT := blind.elim fun _ h => secureT_of h.1 h.2
end Threshold.Moulin.Adaptive
