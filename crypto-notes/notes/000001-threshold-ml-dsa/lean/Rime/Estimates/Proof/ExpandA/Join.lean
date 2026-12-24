import Common.OracleGames.Proof.Chains
import Quantum.Proof.BaseServe
import Rime.Estimates.Proof.ExpandA.Spec
noncomputable section
namespace Rime.Estimates.Wide
open Classical Finset Common
theorem hidden_of {v : Gains} {n : ℕ} {a b x : ℝ} (ha : 0 ≤ a)
    (h : Near a b (v.hideX 1 n (1 / 2 ^ 1400)) (v.hideE 1 n (1 / 2 ^ 1400))) (l : b ≤ x) : a ≤ hidden v n x :=
  chains.2.2.2 _ _ _ _ ha (chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl h)
end Rime.Estimates.Wide
