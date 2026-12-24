import MoulinTracked.Proof.Lines35.KernTab

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem okB : okFrom l1 tb 300 300 = true := by
  iterate 29 refine okFrom_cut 10 (by decide) (by decide +kernel) ?_
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
