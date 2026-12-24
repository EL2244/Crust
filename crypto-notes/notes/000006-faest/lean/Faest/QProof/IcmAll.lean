import Faest.Proof.IdealGs
import Faest.QProof.IcmAvg
import Faest.QProof.IcmForge
import Faest.QProof.IcmForgeBusy
import Faest.QProof.IcmInj
import Faest.QProof.IcmInjCube
import Faest.QProof.IcmMu
import Faest.QProof.IcmMuKeys
import Faest.QProof.IcmPermFirstB
import Faest.QProof.IcmPinsForge
import Faest.QProof.IcmPinsMore
import Faest.QProof.IcmPinsTree
import Faest.QProof.IcmPrg
import Faest.QProof.IcmPrp
import Faest.QProof.IcmResample
import Faest.QProof.IcmSanityDeutsch
import Faest.QProof.IcmSanitySwap
import Faest.QProof.IcmSpr
import Faest.QProof.IcmSprFixed
import Faest.QProof.IcmSprInj
import Faest.QProof.IcmTreeZero
/-! The theorems of the quantum ideal-cipher model. -/
namespace Faest

theorem qLevelsIdeal : QLevelsIdeal := QI.Forge.levels qIdealMU qIdealInj qIdealSPR idealUnguessable

end Faest
