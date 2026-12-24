import Rime.BoundSessions.Proof.Agreement.KeyPrfSpec
import Rime.BoundSessions.Proof.Agreement.KeyShellSpec
import Rime.BoundSessions.Proof.KeyGeneration.Spec
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Shell.toEuf bottom)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shell
export Rime.BoundSessions.Keygen.Shell (toEuf)
end Rime.BoundSessions.Agreement.Keygen.Shell
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen
def solvers : Solvers := ⟨Shell.toEuf, toKem, toPrf, bottom⟩
end Rime.BoundSessions.Agreement.Keygen
