import Rime.Mldsa87.Proof.MarkCell
import Rime.Mldsa87.Proof.MarkGlue
import Rime.Mldsa87.Proof.MarkStep
import Rime.Mldsa87.Proof.MarkWalk
namespace Rime.Lemmas.OneRound.Mark
theorem markRule : MarkRule := markRule_of
  (treeGrows cell (layer tensor weighted) (quiet tensor) (read tensor weighted) (leaf tensor) start)
theorem counted : Counted := counted_of markRule
end Rime.Lemmas.OneRound.Mark
