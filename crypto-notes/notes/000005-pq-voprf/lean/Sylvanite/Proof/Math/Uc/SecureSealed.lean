import Sylvanite.Proof.Math.Uc.Secure
import Sylvanite.Spec.Uc.DataSealed
import Sylvanite.Proof.Math.Uc.ClosedSealed
/-! The sealed simulation claim for a suite, from its cores. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Bridge Scheme Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)}

variable [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] {setup} {n : Numbers}

namespace Supplies
variable (h : Supplies T setup n)
include h

theorem simulatesSealed {Leak} (f : ℕ → Leak) : (T.data setup).SimulatesSealed f
    (fun lim E => real ((T.data setup).spec.mapLeak f) lim E true) n := fun _ hf => by
  rw [red_eq, sim_eq]
  beta_reduce
  have b := SimulatesSealed.mapLeak (S := T.S₀.lower (lazyRead T.β)) (S' := (T.data setup).spec) f
    (Eq.trans (b := T.S₀.reqId) rfl rfl) (Eq.trans (b := P.nMain) rfl rfl)
    (real_eq (setup := setup) h.std f) (h.coresWide hf).simulatesSealed
  convert b using 1

end Supplies
end Sylvanite.Final.Uc
