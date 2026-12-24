import Sylvanite.Spec.Suite
import Sylvanite.Spec.Forms.Sim
import Sylvanite.Proof.Math.Final.SecureSuites
import Sylvanite.Proof.Math.Final.Recall
/-! Steps towards the claims of Challenge/Rom.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Scheme Suites Bridge

private theorem price {a b} (h : a ≤ b) (q) : SimQ.price (2 ^ 41 + 1 + 0) (2 ^ 9) (2 ^ 38) (2 ^ 9) a 3 q ≤
    SimQ.price (2 ^ 41 + 1) (2 ^ 9) (2 ^ 38) (2 ^ 9) b 3 q := by cases q <;> simp only [SimQ.price] <;> omega

set_option maxRecDepth 8000 in
protected theorem _root_.Sylvanite.SuiteId.simulator (s : SuiteId) : Cheap s.D := ⟨simulator_left _ _ _ fun _ => rfl,
  (simulator_bound s.costs s.lastCosts).mono le_rfl (price (by cases s <;> decide))⟩

end Sylvanite.Headline
