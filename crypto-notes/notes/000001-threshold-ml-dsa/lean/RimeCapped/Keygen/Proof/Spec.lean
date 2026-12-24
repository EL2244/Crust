import RimeCapped.Keygen.Proof.PrfSpec
import RimeCapped.Keygen.Proof.ShellEufShape
noncomputable section
namespace RimeCapped.Keygen.Hops
def solvers : Solvers := ⟨Shell.toEuf, toKem, toPrf, bottom⟩
def Claims : Prop := Bound solvers ∧ Grows solvers ∧ Profiled ∧ Shell.EufShape ∧ KemShape ∧ PrfShape
end RimeCapped.Keygen.Hops
