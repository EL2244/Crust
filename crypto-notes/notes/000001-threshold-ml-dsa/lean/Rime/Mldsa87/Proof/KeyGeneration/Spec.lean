import Rime.Mldsa87.Proof.KeyGeneration.PrfSpec
import Rime.Mldsa87.Proof.KeyGeneration.ShellEufShape
/-! # Key generation at ML-DSA-87: the named reductions and the claims -/
noncomputable section
namespace Rime.Mldsa87.Keygen
/-- The forger of identity keys, the distinguishers for ML-KEM-1024 and for F, and the last layer. The bounds of the
masked form, of accept bits first and of the stamped form name these four. -/
def solvers : Solvers := ⟨Shell.toEuf, toKem, toPrf, bottom⟩
/-- The bound for key generation, its growth in the inner bounds, and the counts of calls of the four layers. -/
def Claims : Prop := Bound solvers ∧ Grows solvers ∧ Profiled ∧ Shell.EufShape ∧ KemShape ∧ PrfShape
end Rime.Mldsa87.Keygen
