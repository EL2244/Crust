import Rime.BoundSessions.Proof.KeyGeneration.PrfSpec
import Rime.BoundSessions.Proof.KeyGeneration.ShellEufShape
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (named)
end Rime.BoundSessions.Keygen
noncomputable section
namespace Rime.BoundSessions.Keygen
def solvers : Solvers := ⟨Shell.toEuf, toKem, toPrf, bottom⟩
def Claims : Prop := Bound solvers ∧ Grows solvers ∧ Profiled ∧ Shell.EufShape ∧ KemShape ∧ PrfShape
end Rime.BoundSessions.Keygen
