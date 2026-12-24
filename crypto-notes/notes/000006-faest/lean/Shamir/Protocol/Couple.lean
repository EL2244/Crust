import Shamir.Protocol.CoupleCoins
import Shamir.Protocol.CoupleSolve
import Shamir.Protocol.CoupleFit
import Shamir.Protocol.CoupleHid
import Shamir.Protocol.CoupleQuiet
import Shamir.Protocol.CoupleMirror
import Shamir.Protocol.CoupleBalance
/-! Step 4 of the paper. -/
namespace Faest.Shamir
open Cpl

theorem coupleStep (ho : OffsetStep) (hv : ValueStep) (hr : OrderStep) : CoupleStep :=
  couple ⟨ho, solveStep, fitStep, hidStep, quietStep, balanceStep hv hr, mirrorStep⟩

end Faest.Shamir
