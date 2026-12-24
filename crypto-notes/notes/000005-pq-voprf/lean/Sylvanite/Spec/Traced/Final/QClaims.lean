import Sylvanite.Spec.Traced.Final.Claims
import Sylvanite.Spec.Final.QClaimsSharp
import Sylvanite.Spec.Leak.QExtraClaims
import Sylvanite.Spec.Final.RedSlim
import Sylvanite.Spec.Math.Protocol.Omu.Queries
import Sylvanite.Spec.Lemmas.Math.Final.AverageRom
import Sylvanite.Spec.Math.Quantum.Via
/-! The claims for the API when a quantum adversary sees the trace of every call. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk Quantum Scheme
variable [Leak.Dict] {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx)
  (lo hi c : ℕ) (n : Numbers) (w g : ℕ) (M : Reg Final.Bytes)

noncomputable def qtracedPlay (m : Mode) : Play (Qrom M) Seen :=
  qplayMean (tracedIn cx.s.id m D.specL) D.good M

def QVerifiableT : Prop := ∀ (m : Mode), let E := completeIn cx P lo hi c m
  QVerifiableAt c (qtracedPlay D cx M m) (D.specL.addLeak E) (D.simL.addLeak E) n w

variable [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)]

/-- The reductions `red` run the adversary that computes the traces itself. -/
def QSecureT {R : Type 1} [QRed R (C.suite (proofs C.hashes cl k))]
    (red : ℕ → (Qrom M).Adv Srv (Srv.Ans Shown) Forgery → R) :
    Prop := ∀ (m : Mode), let E := completeIn cx P lo hi c m
  QUnforgeableAt c (qtracedPlay D cx M m) (D.specL.addLeak E) n (fun u A => red u (Tell.srv.told E A)) g ∧
  QPrivateAt c (qtracedPlay D cx M m) (D.specL.addLeak E) (D.simL.addLeak E) n w

end Sylvanite.Impl.Code
