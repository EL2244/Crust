import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Uc.BindMain
import Sylvanite.Proof.Math.Uc.BindLazy
import Sylvanite.Proof.Math.Uc.KeyUniqueSuites
import Sylvanite.Proof.Math.Final.LawsLast
/-! `BindCore` for the suites; `SuiteId.lowers_lazy` gives the hypothesis `hι`. -/
namespace Sylvanite.Suites
open Final Final.Uc Final.Uc.Bind Nizk
set_option maxRecDepth 4000

protected theorem _root_.Sylvanite.SuiteId.ucBind (s : SuiteId) {Leak} {Y : Parties _ _ Leak} [Plainly s.setting Y] {ι} (hι : Bind.Lowers s.setting Y ι)
    {X : (typed s.setting.W Y s.setting.Good).ClientSim} {dev L}
    {U : Aux (shape s.setting.W X dev L (finder s.setting.W s.setting.β) ι)}
    (hU : ∀ ck, U.keyOf ck = s.suite.keyOf s.setting.Good ck.K) : BindCore U bindBound :=
  bindCore _ hι s.keyOk s.good s.lens s.kdfApart s.noShort s.cheap hU

end Sylvanite.Suites
