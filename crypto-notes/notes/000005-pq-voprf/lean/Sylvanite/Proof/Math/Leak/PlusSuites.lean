import Sylvanite.Proof.Math.Leak.PlusHyp
import Sylvanite.Proof.Math.Leak.PlusZk
import Sylvanite.Proof.Math.Leak.PlusCoins
import Sylvanite.Proof.Math.Privacy.Final
import Sylvanite.Proof.Math.Protocol.Theorems
/-! The client hypotheses for the suites that hand out their leakage. -/
open ENNReal
namespace Sylvanite
open Nizk Privacy

namespace Consts
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P}

theorem clientHypPlus {hc : c.Ok} {Good cvk δ εpk ε₁ ε₂ εx εT}
    (h : (C.full c k).ClientHyp (hc.sim (H := C.hashes)) Good c.cp cvk δ εpk ε₁ ε₂ εx εT)
    (hz : (C.simPlus k hc).ZK (fun _ _ _ => True) c.cp δ) :
    (C.fullPlus c k).ClientHyp (C.simPlus k hc) Good c.cp cvk δ εpk ε₁ ε₂ εx εT :=
  h.withCl (sim := (C.simPlus k hc).sim) (cv := c.cv) (by exact costsPlus (C := C) (k := k) hc) hz

end Consts

end Sylvanite
