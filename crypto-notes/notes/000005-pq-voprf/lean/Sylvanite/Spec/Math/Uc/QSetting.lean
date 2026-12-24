import Sylvanite.Spec.Uc.QWrap
import Sylvanite.Spec.Lemmas.Math.Uc.DefsMore
import Sylvanite.Spec.Lemmas.Math.Final.ClientMain
import Sylvanite.Spec.Math.Final.LawsCost
/-! `Aux.kit`: the wrapper's kit (`Wrap.Kit`, Spec/Uc/QWrap.lean) from the proof's functions `Aux`. -/
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
variable {Q A O F Leak : Type} [DecidableEq Q] [Field F] [DecidableEq F] [Fintype A] [Nonempty A]
  [Fintype O] [Nonempty O] {S : Scheme Q (fun _ => A) Leak} {C : S.ClientSim} {P : Shape S C O F}
  (U : Aux P) (bytes : O → Bytes)

def Aux.kit : Wrap.Kit S O := ⟨bytes, U.again, U.okLens, U.relen, U.relenFin⟩

end Sylvanite.Final.Uc
