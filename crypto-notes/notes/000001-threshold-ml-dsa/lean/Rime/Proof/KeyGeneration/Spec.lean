import Rime.Proof.KeyGeneration.PrfSpec
import Rime.Proof.KeyGeneration.ShellEufShape
noncomputable section
namespace Rime.Keygen
def solvers : Solvers := ⟨Shell.toEuf, toKem, toPrf, bottom⟩
def Claims : Prop := Bound solvers ∧ Grows solvers ∧ Profiled ∧ Shell.EufShape ∧ KemShape ∧ PrfShape
end Rime.Keygen
