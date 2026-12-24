import Gyre.Unfiltered.Proof.StrongAhead
import Gyre.Unfiltered.Proof.StrongMask
import Gyre.Unfiltered.Proof.StrongMet
import Gyre.Unfiltered.Proof.StrongSplit
import Gyre.Unfiltered.Proof.StrongTop

namespace Gyre.Unfiltered

theorem stronglyUnforgeable : StronglyUnforgeable :=
  strongTop strongAhead strongMet strongMask strongAll strongSplit

end Gyre.Unfiltered
