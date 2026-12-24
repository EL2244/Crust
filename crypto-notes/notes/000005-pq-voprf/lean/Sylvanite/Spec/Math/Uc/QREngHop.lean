import Sylvanite.Spec.Math.Uc.QREngBase
import Sylvanite.Spec.Math.Uc.QMixEmpty
import Sylvanite.Spec.Math.Uc.QMixTwoDefs
import Sylvanite.Spec.Math.Uc.QMixFaith
import Sylvanite.Spec.Math.Final.SecureSuites
import Sylvanite.Spec.Math.Uc.QMixRightInst
import Sylvanite.Spec.Math.Uc.QDevRenDefs
import Sylvanite.Spec.Math.Uc.QHonestMain
/-! `renamer` with a memory of its last call that has a class, and the simulator `mixed'` built on it. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite

namespace Final.Uc
open Quantum Model Mix Bridge Nizk Privacy
open Sylvanite.Comp hiding pure
attribute [local instance] xrNe
variable {P : Params} {C : Consts P} {E : Type} [Field E] [Fintype E] [Algebra (ZMod P.q) E]
  {c : ClientCfg P E} {k : KeyCfg P} {QR K : Type} {RR : QR → Type} [∀ q, Fintype (RR q)]
  [∀ q, Nonempty (RR q)]
namespace QF
open Foreign
variable (W : (C.suite (Nz C c k)).Codec) (Good : P.PkWit → Prop) (pc : Picks C c k) (cz : Z C c k QR → Option K)

/-- Hash calls have the classes `cz`. -/
abbrev clsC : Z C c k QR ⊕ Foreign.FQ Digest Bytes → Option K := Sum.elim cz fun _ => none

/-- `renamer`, except that a call with a class is not made again if it equals the last such call. -/
noncomputable def renamer' (M : Reg (Z C c k QR)) :=
  (physW (renamer (RR := RR) W Good pc M)).memo (clsC cz · ≠ none)

variable {S : Scheme Bytes (RB Bytes Block) ℕ} {M : Reg Bytes}

/-- `Mix.final` with that transformer. -/
noncomputable def mixed' (D : Uc.Dummy S) (u : ℕ)
    (V : Open (RB Bytes Block) Digest (RZ C c k QR RR) (RC₀ C c k QR RR) M ℕ) : QSim (RB Bytes Block) Digest M ℕ :=
  Mix.final D u V (renamer' W Good pc cz V.reg.left) (pointOf W)

end QF

end Final.Uc

end Sylvanite
