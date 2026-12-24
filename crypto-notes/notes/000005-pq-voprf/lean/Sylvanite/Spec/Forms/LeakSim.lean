import Sylvanite.Spec.Math.Final.LazyNear
import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Math.Leak.CoreSuites
import Sylvanite.Spec.Suite
import Sylvanite.Spec.Math.Quantum.KeyGenOmu
import Sylvanite.Spec.Math.Final.LawsCost
import Sylvanite.Spec.Math.Quantum.OmuExt
import Sylvanite.Spec.Math.Quantum.OmuPlay
import Sylvanite.Spec.Math.Quantum.ChainSuites
import Sylvanite.Spec.Math.Protocol.WireTheorems
import Sylvanite.Spec.Math.Quantum.ZkDefs
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Spec.Math.Final.SecureSuites
import Sylvanite.Spec.Final.RedRecall
/-!
The calls of the POPRF simulator for the parties of Spec/Leak/Protocol.lean, as `Cheap` in Spec/Forms/Sim.lean.
-/
namespace Sylvanite.Headline
open Final Scheme Suites Bridge Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes c k))

/-- The simulator of `poprf` is the one over typed hash calls, read from strings, and that one makes
at most 5 calls per hash query and about one honest party's calls otherwise. -/
def CheapL : Prop :=
  let Y := (typed D.W (Leak.parties (shows _ c k) D.W) D.Good).simulator
    (Leak.lastT _ D.W D.Good) (Leak.clientSim _ D.W D.Good) (M := Rom.via D.β.lower)
  D.specL.simulator D.lastL D.simL (M := Rom) =
    (Y.up D.β.lower fun q => Comp.ask (R := TR C _) (.inl q)).down D.β.lower ∧
  Y.Bounded 5 (SimQ.price (2 ^ 41 + 1) (2 ^ 9) (2 ^ 38) (2 ^ 9) 32 4)

end Sylvanite.Headline
