import Rime.Proof.Lemmas.Hints.Defs
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Avg
-- A copy of `Rime.Proof.Lemmas.CommitReveal.IDefs`, cut to what is used here, with no constant changed.
open scoped BigOperators Matrix

namespace Rime.Lemmas.CommitReveal.I
open Common (Fq)
open Common.Smoothing (Mat nega rmul)
open Common.Smoothing (barA red)

theorem red_add {ι : Type} (x y : ι → ℤ) : red (x + y) = red x + red y := by
  funext i; simp [red]

end Rime.Lemmas.CommitReveal.I
