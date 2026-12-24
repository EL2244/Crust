import Sylvanite.Spec.Traced.Final.QClaims
import Sylvanite.Proof.Leak.Final.Claims
import Sylvanite.Proof.Math.Leak.QExtraSharp
/-! The claims for the API when a quantum adversary sees the trace of every call. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme
variable [Leak.Dict] {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx)
  (lo hi c : ℕ) (n : Numbers) (w g : ℕ) (M : Reg Final.Bytes)

variable [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)]

variable {D cx lo hi c n w g M} (r : TracedRefines D cx lo hi c)
include r

omit [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)] in
theorem qverifiableT (s : D.QVerifiableL (D.specL.play D.good (Qrom M)) n w) :
    QVerifiableT D cx lo hi c n w M := fun m => by
  rw [qtracedPlay, qplayMean_eq (r m)]; exact QVerifiable.addLeak (completesIn ..) s

theorem qsecureT {R : Type 1} [QRed R (C.suite (proofs C.hashes cl k))] {red : _ → _ → R}
    (u : D.QUnforgeableL (D.specL.play D.good (Qrom M)) n red g)
    (p : D.QPrivateL (D.specL.play D.good (Qrom M)) n w) : QSecureT D cx lo hi c n w g M red :=
  fun m => by
    rw [qtracedPlay, qplayMean_eq (r m)]
    exact ⟨QUnforgeable.addLeak (completesIn ..) u, QPrivate.addLeak (completesIn ..) p⟩

end Sylvanite.Impl.Code
