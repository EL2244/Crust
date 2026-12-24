import Sylvanite.Spec.Traced.Final.ModeComplete
import Sylvanite.Spec.Code.Final.Meets
import Sylvanite.Spec.Leak.Data
import Sylvanite.Spec.Leak.ExtraClaims
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Lemmas.Math.Final.TransferLeak
/-! The claims for the API when the adversary sees the trace of every call. -/
open Aeneas Aeneas.Std sylvanite_core
namespace Sylvanite.Impl.Code
open Final Bridge Leak Nizk
variable [δ : Dict]

variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {cl : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes cl k)) (cx : params_ctx.Ctx) (lo hi c : ℕ)

/-- For every oracle, the API with its traces refines the specification with its leakage completed. -/
def TracedRefines : Prop := ∀ (m : Mode) O,
  Nonempty ((tracedIn cx.s.id m D.specL O).Refines (D.specL.addLeak (completeIn cx P lo hi c m)) O)

/-- The games of the API when the hash function is uniformly random and every call shows its trace. -/
noncomputable def tracedPlay (m : Mode) : Play Rom Seen := playMean (tracedIn cx.s.id m D.specL) D.good

variable [Nonempty (Fin (C.suite (proofs C.hashes cl k)).P.m)] (n : Numbers)

def SecureT : Prop := ∀ (m : Mode), let E := completeIn cx P lo hi c m
  SecureAt (Z := C.suite _) c (tracedPlay D cx m) (D.specL.addLeak E) (D.simL.addLeak E) (D.lastL.addLeak E)
    ((D.specL.simulator D.lastL D.simL (M := Rom)).addLeak E) (D.setup fun _ _ => pure (Data.emptyTag, [])) n
    (D.redL.own.told D.specL E)

def VerifiableT : Prop := ∀ (m : Mode), let E := completeIn cx P lo hi c m
  VerifiableAt c (tracedPlay D cx m) (D.specL.addLeak E) (D.simL.addLeak E) n

end Sylvanite.Impl.Code
