import Faest.Proof.SepAny
import Faest.Proof.SepAttack
import Faest.Proof.SepCalls
import Faest.Proof.SepFinal
import Faest.Proof.SepHidingB
import Faest.Proof.SepHit
import Faest.Proof.SepHybrid
import Faest.Proof.SepIndep
import Faest.Proof.SepJoint
import Faest.Proof.SepNum
import Faest.Proof.SepOw
import Faest.Proof.SepPins
import Faest.Proof.SepPinsC
import Faest.Proof.SepPrpTight
import Faest.Proof.SepRecover
import Faest.Proof.SepSimCount
import Faest.Proof.SepSimError
import Faest.Proof.SepTree
import Faest.Proof.SepWrong
/-! The theorems of `Faest/Spec/Separation.lean` that combine several steps. -/
namespace Faest.Sep

theorem brkAttack : BrkAttack := brkAttack_of @figure_of
theorem brkSimulated : BrkSimulated := forBrk_of fun _ _ _ hg _ ha _ _ _ _ _ hR =>
  ⟨unbrk_calls hR, fun _ _ h => unbrk_asks h, unbrk_close hg (window hg) ha hR⟩
theorem brkHarmless : BrkHarmless := brkHarmless_of brkSimulated forward
theorem brkOneWay : BrkOneWay := brkOneWay_of forward
theorem separation : Separation := separation_of brkAttack brkHarmless
theorem brkBreaksHiding : BrkBreaksHiding := brkBreaksHiding_of @window @someHit
theorem separationTree : SeparationTree := separationTree_of brkBreaksHiding brkHarmless @figure_of
theorem separationAny : SeparationAny := separationAny_of brkAttack brkHarmless
theorem separationOracle : SeparationOracle := separationOracle_of brkBreaksHiding brkHarmless @figure_of
theorem simulatorLocal : SimulatorLocal := simulatorLocal_of brkSimulated
theorem brkTight : BrkTight := brkTight_of @window
theorem brkJointBudget : BrkJointBudget := brkJointBudget_of @window

end Faest.Sep
