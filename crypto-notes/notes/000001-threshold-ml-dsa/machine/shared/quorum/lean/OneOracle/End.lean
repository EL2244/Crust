import OneOracle.Join
import OneOracle.Same
import OneOracle.CountA
import Moulin.End
import Moulin.EndQ
import Moulin.EndT
import Moulin.EndTQ
import Moulin.EndH
import MoulinBinary.EndX
import MoulinBinary.EndTQ
/-! The end theorems of Moulin that rest on lattice problems, with SelfTargetMSIS with one oracle. -/
namespace Threshold.Moulin.OneOracle
open Skel Processor
/-- **On the program text.** -/
theorem secure (c : Bool) : Secure (way c) JCode.entry reduction := fun W A q n k r g γ a b d e f i j l m =>
  .of (refines.elim fun _ h => reduce_few h.1 W k r g e f i) (back sameM.1 Moulin.secure W A q n k r g γ a b d e f i j l m)
theorem secureT (c : Bool) : SecureT (way c) JCode.entry reductionT := fun W C A q n k r g γ a o b d e f i j l m =>
  .of (refines.elim fun _ h => reduceT_few h.1 W k r g C e f i) (back sameM.2.1 Moulin.secureT W C A q n k r g γ a o b d e f i j l m)
theorem hidden (c : Bool) : Hidden (way c) JCode.entry reductionH := fun W A q n k r g γ a b d e f i j l m =>
  .of (refines.elim fun _ h => reduceH_few h.1 W k r g e f i) (back sameM.2.2.1 Moulin.hidden W A q n k r g γ a b d e f i j l m)
theorem secureQ : SecureQ wayQ JCode.entry reductionQ := fun G W A q n k r g γ a b d e p f i j l m =>
  .of (refines.elim fun _ h => reduceQ_few h.1 W k r g f i) (back sameM.2.2.2.1 Moulin.secureQ G W A q n k r g γ a b d e p f i j l m)
theorem secureTQ : SecureTQ wayQ JCode.entry reductionTQ := fun G W C A q n k r g γ a o b d e p f i j l m =>
  .of (refines.elim fun _ h => reduceTQ_few h.1 W k r g C f i) (back sameM.2.2.2.2.1 Moulin.secureTQ G W C A q n k r g γ a o b d e p f i j l m)
/-- **On machine code.** -/
theorem secureOn (c : Bool) : SecureOn (way c) (moulin JCode.entry) JCode.entry (On.reduce (On.shows JCode.entry) JCode.entry fits) :=
  fun W A q n k r g γ a b d e z f i j l m => .of
    (refines.elim fun _ h => reduce_few (On.refines_opened h.1) W k r g e (On.budget_wrap f) (On.budget_wrap i))
    (back (congrFun (congrFun sameM.2.2.2.2.2.1 _) _) On.secure W A q n k r g γ a b d e z f i j l m)
theorem secureOnT (c : Bool) : SecureOnT (way c) (moulin JCode.entry) JCode.entry (On.reduceT (On.shows JCode.entry) JCode.entry fits) :=
  fun W C A q n k r g γ a o b d e z f i j l m => .of
    (refines.elim fun _ h => reduceT_few (On.refines_opened h.1) W k r g C e (On.budget_wrapT f) (On.budget_wrapT i))
    (back (congrFun (congrFun sameM.2.2.2.2.2.2.1 _) _) On.secureT W C A q n k r g γ a o b d e z f i j l m)
theorem hiddenOn (c : Bool) : HiddenOn (way c) (moulin JCode.entry) JCode.entry (On.reduceH (On.shows JCode.entry) JCode.entry fits) :=
  fun W A q n k r g γ a b d e z f i j l m => .of
    (refines.elim fun _ h => reduceH_few (On.refines_opened h.1) W k r g e (On.budget_wrap f) (On.budget_wrap i))
    (back (congrFun (congrFun sameM.2.2.2.2.2.2.2.1 _) _) On.hidden W A q n k r g γ a b d e z f i j l m)
theorem secureOnQ : SecureOnQ wayQ (moulin JCode.entry) JCode.entry (On.reduceQ (On.shows JCode.entry) JCode.entry fits) :=
  fun G W A x q n k r g γ a b d e p z f i j l m => .of
    (refines.elim fun _ h => reduceQ_few (On.refines_opened h.1) W k r g (On.budgetQ_wrap f) (On.budgetQ_wrap i))
    (back (congrFun (congrFun sameM.2.2.2.2.2.2.2.2.1 _) _) On.secureQ G W A x q n k r g γ a b d e p z f i j l m)
theorem secureOnTQ : SecureOnTQ wayQ (moulin JCode.entry) JCode.entry (On.reduceTQ (On.shows JCode.entry) JCode.entry fits) :=
  fun G W C A x q n k r g γ a o b d e p z f i j l m => .of
    (refines.elim fun _ h => reduceTQ_few (On.refines_opened h.1) W k r g C (On.budgetQ_wrapT f) (On.budgetQ_wrapT i))
    (back (congrFun (congrFun sameM.2.2.2.2.2.2.2.2.2 _) _) On.secureTQ G W C A x q n k r g γ a o b d e p z f i j l m)
end Threshold.Moulin.OneOracle
