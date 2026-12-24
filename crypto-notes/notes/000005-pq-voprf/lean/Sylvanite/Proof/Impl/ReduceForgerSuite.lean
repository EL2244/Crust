import Sylvanite.Proof.Impl.ReduceForger
import Sylvanite.Proof.Impl.ReduceDummy
import Sylvanite.Proof.Impl.ReduceTidySuite
/-! The fresh servers of a short Sylvanite setting satisfy `GoodServers`. -/
open Aeneas Aeneas.Std sylvanite_core ENNReal

namespace Sylvanite.Impl.Forger
open Final Cost Scheme
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {T : Setting C N} {cx : params_ctx.Ctx}
  {wf : Ctx.WF cx C}

theorem goodServers (h : T.Short) : GoodServers T.strS.fresh :=
  fun O => ⟨_, nofun, Setting.servers_good h O⟩

end Sylvanite.Impl.Forger
