import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.BoundSessions.Proof.Sessions.Spec
import Rime.Proof.Box.OneJoinBase
import Rime.Proof.End.Table
import Rime.Proof.Figures.Bridge
import Rime.Proof.HashBytes.Join
import Rime.Proof.KeyGeneration.ShellInvEval
import Rime.Proof.KeyGeneration.ShellRunGo
import Rime.Proof.KeyGeneration.ShellText
import Rime.Proof.Oracle.Lifted.Base
import Rime.Witness.Live.KeyEval
import Shared.Circuit.Base1
namespace Rime.BoundSessions
theorem met : Whole.Met := fun ρ h =>
  let ⟨W, C', ld, w, f, a, b, c⟩ := (Rime.Whole.met_at _ _ rfl rfl).2 ρ h; ⟨W, C', ld, w, f, a, b, .inl c⟩
end Rime.BoundSessions
