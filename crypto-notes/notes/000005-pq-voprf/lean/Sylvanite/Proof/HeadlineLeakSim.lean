import Sylvanite.Spec.Suite
import Sylvanite.Spec.Forms.LeakSim
import Sylvanite.Proof.Math.Leak.SecureSuites
import Sylvanite.Proof.Math.Final.Recall
/-! HeadlineSim.lean for the parties of Spec/Leak/Protocol.lean. -/
namespace Sylvanite.Headline
open Final Scheme Suites Bridge Nizk
variable {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (D : Data C (proofs C.hashes c k))

private theorem price {a b} (h : a ≤ b) (q) : SimQ.price (2 ^ 41 + 1 + 0) (2 ^ 9) (2 ^ 38) (2 ^ 9) a 4 q ≤
    SimQ.price (2 ^ 41 + 1) (2 ^ 9) (2 ^ 38) (2 ^ 9) b 4 q := by cases q <;> simp only [SimQ.price] <;> omega

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.leak_simulator (s : SuiteId) : CheapL s.D := ⟨simulator_left _ _ _ fun _ => rfl,
  (simulator_bound s.leak_costs (s.setting.lastCosts_leak (e := 2 ^ 10) (by cases s <;> decide +kernel))).mono
    le_rfl (price (by cases s <;> decide))⟩

end Sylvanite.Headline
