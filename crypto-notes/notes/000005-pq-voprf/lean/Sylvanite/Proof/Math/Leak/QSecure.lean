import Sylvanite.Proof.Math.Leak.QServers
import Sylvanite.Proof.Math.Leak.Secure
/-! The quantum claims of Spec/Leak/Data.lean for a suite, from its cores. -/
open ENNReal
namespace Sylvanite.Final.Data
open Nizk Quantum
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes c k))
  {T : Setting C (proofs C.hashes c k)} {setup} (e : T.data setup = D) {n : Numbers}
  (a : T.QLeakCores (shows _ c k) n.b) {M : Reg Bytes}
include e a

theorem qprivateL : D.QPrivateL (D.specL.play D.good (Qrom M)) n 12 := by
  subst e; exact a.qprivate

theorem qverifiableL (d : T.QDevBitsL (shows _ c k) n.e) :
    D.QVerifiableL (D.specL.play D.good (Qrom M)) n 12 := by
  subst e; exact a.verifiable _ d

end Sylvanite.Final.Data
