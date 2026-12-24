import Common.Tools.Prog
import Shared.Gauss.Lemmas.GadgetFreshGraupel
noncomputable section
namespace Graupel.Proof.Hops.Core
open Classical Finset Function Common
variable {β : Type}
theorem lazy_sample {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (q : PMF α) (f : α → Prog Z V β) (T) :
    lazy ν (sample q >>= f) T = q.bind fun a => lazy ν (f a) T := rfl
theorem fixed_sample {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) (q : PMF α) (f : α → Prog Z V β) :
    fixed g (sample q >>= f) = q.bind fun a => fixed g (f a) := rfl
end Graupel.Proof.Hops.Core
