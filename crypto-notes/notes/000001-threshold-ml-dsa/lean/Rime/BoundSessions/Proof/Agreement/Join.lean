import Rime.BoundSessions.Proof.Agreement.KeyDrawTop
import Rime.BoundSessions.Proof.Agreement.KeyEndTop
import Rime.BoundSessions.Proof.Agreement.KeyIdle
import Rime.BoundSessions.Proof.Agreement.KeyJoin
import Rime.BoundSessions.Proof.Agreement.KeyKemTop
import Rime.BoundSessions.Proof.Agreement.KeyLateLazy
import Rime.BoundSessions.Proof.Agreement.KeyNameTop
import Rime.BoundSessions.Proof.Agreement.KeyPairTop
import Rime.BoundSessions.Proof.Agreement.KeyPrfTop
import Rime.BoundSessions.Proof.Agreement.KeyRoleTop
import Rime.BoundSessions.Proof.Agreement.KeySeedTop
import Rime.BoundSessions.Proof.Agreement.KeyShellTop
import Rime.BoundSessions.Proof.Agreement.KeySpec
import Rime.BoundSessions.Proof.Agreement.KeyTossTop
import Rime.BoundSessions.Proof.KeyGeneration.KemShape
import Rime.Proof.Tools.All
namespace Rime.BoundSessions.Agreement.Keygen
theorem bound : Bound solvers ∧ Grows solvers :=
  ⟨joins solvers tools (seeds tools) (shell tools) (draws tools) (roles tools) (kems tools) (names tools) (pads tools) (lates tools)
    (randoms tools) (tosses tools) (opens tools) idles (ends tools) Keygen.counts, grows solvers⟩
end Rime.BoundSessions.Agreement.Keygen
