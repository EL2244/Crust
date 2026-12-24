import Sylvanite.Proof.Math.Uc.SecureSuites
import Sylvanite.Proof.Math.Uc.SecureSealed
import Sylvanite.Proof.Math.Uc.Cheap
import Sylvanite.Proof.Math.Uc.Pinned
/-! The calls of the simulators, the keys that servers release, and authenticated responses, for the suites. -/
namespace Sylvanite.Final.Uc
open Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} {setup}

theorem Std.frugal (s : Std T) {Leak} (f : ℕ → Leak) :
    (T.data setup).Frugal f fun lim E => real ((T.data setup).spec.mapLeak f) lim E true :=
  have h : ((T.data setup).ucSim.mapLeak f).Cheap (outside C) (2 ^ 31) (SimQ.cost (2 ^ 41) (2 ^ 30) (2 ^ 38) (2 ^ 23) 32 67) :=
    Supplies.sim_eq (setup := setup) ▸ ((s.setting.cheap s.offShape).mono (by norm_num)).mapLeak f
  ⟨h, fun _ _ => Jkx.cheap h (fun q => by cases q <;> norm_num [SimQ.cost]) (fun _ _ _ _ _ => by norm_num [SimQ.cost])
      fun _ _ _ => by norm_num [SimQ.cost],
    keepsKey (((republishes_typed ..).lower _).mapLeak f)⟩

end Sylvanite.Final.Uc

namespace Sylvanite.Suites
open Final Uc
set_option maxRecDepth 8000

protected theorem _root_.Sylvanite.SuiteId.ucFrugal (s : SuiteId) {Leak} (f : ℕ → Leak) : s.D.Frugal f
    (fun lim E => Uc.real (s.D.spec.mapLeak f) lim E true) :=
  Std.frugal (setup := (s.setup ·)) s.std f

protected theorem _root_.Sylvanite.SuiteId.simulatesSealed (s : SuiteId) {Leak} (f : ℕ → Leak) : s.D.SimulatesSealed f
    (fun lim E => Uc.real (s.D.spec.mapLeak f) lim E true) s.numbers :=
  s.supplies.simulatesSealed f

end Sylvanite.Suites
