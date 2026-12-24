import Model.PM.Ok
import Model.PM.Bud
import Model.PM.Blk
import Model.PM.Apart
import Model.PM.Renyi
import Model.PM.One
import Model.PM.Late
import Model.PM.Cut
import Model.PM.Ball
import Model.PM.Swap
import Model.PM.Alg
import Model.PM.Case
import Model.PM.Shift
import Model.PM.Hard
import Model.PM.Tail
import Model.PM.Single
/-! The tails of the strong form. -/
namespace E2E.PM
theorem ends : StOk := stOk
theorem stTail : StTail := tail_of ⟨stBlk, stBud, stApart, stRenyi, stOne, stLate, stCut, stBall, stSwap, stAlg, stCase, stShift, stHard⟩
theorem asksM : StAsks := stAsks
theorem singleTail : ∀ n Q qH qM : Nat, ∀ T : Nat → Env → Adv2, AG.Within2 T qH qM →
    Skel.lsum (List.range Q) (fun j => envLaw.E fun E => succ3 single E n (T j E)) ≤
      Q * (succSIS sisStd (sisOne n Q T) + ((qH : Rat) + 101 * qM + 6) ^ 2 / 2 ^ 384) := stSingle stAlg
end E2E.PM
