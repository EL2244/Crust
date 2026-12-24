import Sylvanite.Spec.Lemmas.Math.Final.ClientClosed
import Sylvanite.Spec.Math.Final.LawsLast
import Sylvanite.Spec.Final.QClaims
import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.KeyGenOmu
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Spec.Math.Quantum.ChainSuites
import Sylvanite.Spec.Math.Protocol.WireTheorems
import Sylvanite.Spec.Math.Quantum.ZkDefs
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Spec.Lemmas.Math.Final.TransferLeak
/-! The reduction from a forger against many keys on strings to one against a single key. -/
open ENNReal
namespace Sylvanite.Final
open Bridge Scheme Model Suites Quantum
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {M : Reg Bytes}

/-- From a forger against `u` keys on strings to one against a single key. -/
noncomputable def Setting.qguess (T : Setting C N) (u : ℕ)
    (A : (Qrom M).Adv Srv (Srv.Ans ℕ) Forgery) : OneAdv (T.qmodel M) ℕ :=
  T.sch.fresh.guess (u - 1 + 1) (upA T.β.lower askStr A)

end Sylvanite.Final
