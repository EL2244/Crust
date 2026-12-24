import Common.Smoothing.Proof.Negacyclic
import Shared.Gauss.Lemmas.GadgetFresh

open Finset Matrix
open scoped BigOperators

namespace Shared.Mldsa.Rime.C
open Common.Smoothing (nega rmul)

def Q (a x : Fin 256 → ℝ) : ℝ := x ⬝ᵥ (nega a *ᵥ x)
def conj (a : Fin 256 → ℝ) : Fin 256 → ℝ := fun m => if m = 0 then a 0 else -a (-m)

end Shared.Mldsa.Rime.C
