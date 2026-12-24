import Common.Smoothing.Proof.Defs
import Shared.Gauss.Lemmas.GadgetFresh

open scoped BigOperators Matrix

namespace Shared.Mldsa.Whiteout.I
open Common (Fq)
open Common.Smoothing (Mat nega rmul)
open Common.Smoothing (barA red)

theorem red_add {ι : Type} (x y : ι → ℤ) : red (x + y) = red x + red y := by
  funext i; simp [red]

end Shared.Mldsa.Whiteout.I
