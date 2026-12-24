import Sylvanite.Spec.Math.Numbers.Rows
import Sylvanite.Proof.Math.Protocol.Theorems
import Sylvanite.Proof.Math.Protocol.Client.Game
/-! The entry for sessions in the table of bounds. -/
namespace Sylvanite.Numbers

protected theorem _root_.Sylvanite.SuiteId.simulated (s : SuiteId) :
    Simulated s.suite (s.clOk.sim (H := s.C.hashes)) s.priv.Good s.viewBits := fun G _ env _ _ _ _ a b c t => by
  obtain ⟨⟨_, c1⟩, ⟨_, c2⟩, z, v, sh, ⟨_, e⟩, sp⟩ := s.client
  exact (Suite.clients_close c1 c2 z v sh e sp G env a b c).mono
    (Suite.clientErr_le (wideMax_le (by cases s <;> decide +kernel)) Nizk.KeyCfg.card_digest (by cases s <;> decide +kernel)
      (by cases s <;> decide +kernel) s.viewTries (by cases s <;> decide +kernel) t)

end Sylvanite.Numbers
