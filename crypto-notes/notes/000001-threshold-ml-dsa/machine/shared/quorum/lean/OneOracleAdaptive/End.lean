import OneOracle.End
import OneOracleAdaptive.Same
import OneOracleAdaptive.Count
import OneOracleAdaptive.Guess
import Adaptive.EndM
import Adaptive.EndSeed
import Adaptive.GuessEnd
import AdaptiveBinary.EndM
import AdaptiveBinary.EndSeed
import AdaptiveBinary.EndSide
import AdaptiveBinary.EndT
import AdaptiveBinary.GuessEnd
/-! The end theorems under adaptive corruption that rest on SelfTargetMSIS with one oracle. -/
namespace Threshold.Moulin.OneOracle
open Skel Processor
open On (refines_opened within_wrap shows)
open Guess (given_wrap given_wrapQ)
theorem Bounds.of {i x y B z ν γ} (p : reads (3 * z.all 0) B.solve) (h : Bounds dual x y B z ν γ) : Bounds (way i) x y B z ν γ :=
  have t := covers i p h.2
  ⟨⟨wider (Rat.add_le_add_right.2 (Rat.add_le_add_right.2 (grow _ Rat.natCast_nonneg (by decide +kernel) t.1))) h.1.1, h.1.2⟩, t.2⟩
theorem BoundsS.of {i x B z ν γ} (p : reads (3 * z.all 0) B.solve) (h : BoundsS dual x B z ν γ) : BoundsS (way i) x B z ν γ :=
  have t := covers i p h.2.2.2
  ⟨wider (Rat.add_le_add_right.2 (grow _ Rat.natCast_nonneg (by decide +kernel) t.1)) h.1, h.2.1, h.2.2.1, t.2⟩
theorem summed {x L P Q} (h : Guess.Summed x L P) (f : ∀ β y, P β y → Q β y) : Guess.Summed x L Q :=
  let ⟨y, a, b⟩ := h; ⟨y, a, fun β m => f β _ (b β m)⟩

/-- **On the program text.** -/
theorem secureA (c : Bool) : SecureA (way c) JCode.entry Adaptive.reduction := fun W A z ν γ w =>
  .of (refines.elim fun _ h => lateA_few h.1 w) (back sameA.1 Adaptive.secure W A z ν γ w)
theorem secureTA (c : Bool) : SecureTA (way c) JCode.entry Adaptive.reductionT := fun W C A z ν γ o w =>
  .of (refines.elim fun _ h => lateT_few h.1 C w) (back sameA.2.1 Adaptive.secureT W C A z ν γ o w)
theorem secureS (c : Bool) : SecureS (way c) JCode.entry Adaptive.reductionD := fun W A z ν γ w =>
  .of (refines.elim fun _ h => lateD_few h.1 w) (back sameA.2.2.1 Adaptive.secureS W A z ν γ w)
theorem secureTS (c : Bool) : SecureTS (way c) JCode.entry Adaptive.reductionTD := fun W C A z ν γ o w =>
  .of (refines.elim fun _ h => lateTD_few h.1 C w) (back sameA.2.2.2.1 Adaptive.secureTS W C A z ν γ o w)
theorem hiddenA (c : Bool) : HiddenA (way c) JCode.entry Adaptive.reductionH := fun W A z ν γ w =>
  .of (refines.elim fun _ h => lateH_few h.1 w) (back sameA.2.2.2.2.1 Adaptive.hidden W A z ν γ w)
theorem boundA (c : Bool) : BoundA (way c) JCode.entry Adaptive.reductionB := fun W A z ν γ w =>
  .of (refines.elim fun _ h => lateB_few h.1 w) (back sameA.2.2.2.2.2.2.1 Adaptive.bound W A z ν γ w)
theorem picked (c : Bool) : Picked (way c) JCode.entry Guess.reduction := fun W P A γ q n k r g w =>
  summed (back sameG.1 Guess.secure W P A γ q n k r g w) fun β _ => .of (refines.elim fun _ h => guess0_few h.1 w β)
theorem pickedT (c : Bool) : PickedT (way c) JCode.entry Guess.reductionT := fun W C P A γ q n k r g o w =>
  summed (back sameG.2.1 Guess.secureT W C P A γ q n k r g o w) fun β _ => .of (refines.elim fun _ h => guessT_few h.1 w β)
theorem pickedQ : PickedQ wayQ JCode.entry Guess.reductionQ := fun G W P A γ q n k r g p w =>
  summed (back sameG.2.2.1 Guess.secureQ G W P A γ q n k r g p w) fun β _ => .of (refines.elim fun _ h => guessQ_few h.1 w β)
theorem pickedTQ : PickedTQ wayQ JCode.entry Guess.reductionTQ := fun G W C P A γ q n k r g o p w =>
  summed (back sameG.2.2.2.1 Guess.secureTQ G W C P A γ q n k r g o p w) fun β _ => .of (refines.elim fun _ h => guessTQ_few h.1 w β)
/-- **On machine code.** -/
theorem secureOnA (c : Bool) : SecureOnA (way c) (moulin JCode.entry) JCode.entry Adaptive.reductionOn := fun W A z ν γ w b =>
  .of (refines.elim fun _ h => lateA_few (refines_opened h.1) (within_wrap id w))
    (back (congrFun (congrFun sameA.2.2.2.2.2.2.2.2.1 _) _) Adaptive.secureOn W A z ν γ w b)
theorem secureOnTA (c : Bool) : SecureOnTA (way c) (moulin JCode.entry) JCode.entry Adaptive.reductionOnT := fun W C A z ν γ o w b =>
  .of (refines.elim fun _ h => lateT_few (refines_opened h.1) C (within_wrap id w))
    (back (congrFun (congrFun sameA.2.2.2.2.2.2.2.2.2.1 _) _) Adaptive.secureOnT W C A z ν γ o w b)
theorem secureOnS (c : Bool) : SecureOnS (way c) (moulin JCode.entry) JCode.entry Adaptive.reductionOnD := fun W A z ν γ w b =>
  .of (refines.elim fun _ h => lateD_few (refines_opened h.1) (within_wrap id w))
    (back (congrFun (congrFun sameA.2.2.2.2.2.2.2.2.2.2.1 _) _) Adaptive.secureOnS W A z ν γ w b)
theorem secureOnTS (c : Bool) : SecureOnTS (way c) (moulin JCode.entry) JCode.entry Adaptive.reductionOnTD := fun W C A z ν γ o w b =>
  .of (refines.elim fun _ h => lateTD_few (refines_opened h.1) C (within_wrap id w))
    (back (congrFun (congrFun sameA.2.2.2.2.2.2.2.2.2.2.2.1 _) _) Adaptive.secureOnTS W C A z ν γ o w b)
theorem hiddenOnA (c : Bool) : HiddenOnA (way c) (moulin JCode.entry) JCode.entry Adaptive.reductionOnH := fun W A z ν γ w =>
  .of (refines.elim fun _ h => lateH_few (refines_opened h.1) (within_wrap id w.1))
    (back (congrFun (congrFun sameA.2.2.2.2.2.2.2.2.2.2.2.2.1 _) _) Adaptive.hiddenOn W A z ν γ w)
theorem boundOnA (c : Bool) : BoundOnA (way c) (moulin JCode.entry) JCode.entry Adaptive.reductionOnB := fun W A z ν γ w b =>
  .of (refines.elim fun _ h => lateB_few (refines_opened h.1) (within_wrap id w))
    (back (congrFun (congrFun sameA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _) _) Adaptive.boundOn W A z ν γ w b)
theorem pickedOn (c : Bool) :
    PickedOn (way c) (moulin JCode.entry) JCode.entry (Guess.reduceOn (shows JCode.entry) JCode.entry fits) := fun W P A γ q n k r g b w =>
  summed (back (congrFun (congrFun sameG.2.2.2.2.1 _) _) Guess.secureOn W P A γ q n k r g b w) fun β _ =>
    .of (refines.elim fun _ h => guess0_few (refines_opened h.1) (given_wrap w) β)
theorem pickedOnT (c : Bool) :
    PickedOnT (way c) (moulin JCode.entry) JCode.entry (Guess.reduceOnT (shows JCode.entry) JCode.entry fits) := fun W C P A γ q n k r g o b w =>
  summed (back (congrFun (congrFun sameG.2.2.2.2.2.1 _) _) Guess.secureOnT W C P A γ q n k r g o b w) fun β _ =>
    .of (refines.elim fun _ h => guessT_few (refines_opened h.1) (given_wrap w) β)
theorem pickedOnQ : PickedOnQ wayQ (moulin JCode.entry) JCode.entry (Guess.reduceOnQ (shows JCode.entry) JCode.entry fits) :=
  fun G W P A x γ q n k r g p b w =>
  summed (back (congrFun (congrFun sameG.2.2.2.2.2.2.1 _) _) Guess.secureOnQ G W P A x γ q n k r g p b w) fun β _ =>
    .of (refines.elim fun _ h => guessQ_few (refines_opened h.1) (given_wrapQ w) β)
theorem pickedOnTQ : PickedOnTQ wayQ (moulin JCode.entry) JCode.entry (Guess.reduceOnTQ (shows JCode.entry) JCode.entry fits) :=
  fun G W C P A x γ q n k r g o p b w =>
  summed (back (congrFun (congrFun sameG.2.2.2.2.2.2.2 _) _) Guess.secureOnTQ G W C P A x γ q n k r g o p b w) fun β _ =>
    .of (refines.elim fun _ h => guessTQ_few (refines_opened h.1) (given_wrapQ w) β)
end Threshold.Moulin.OneOracle
