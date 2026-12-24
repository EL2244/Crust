import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem okA : okFrom l1 tb 0 400 = true := by
  iterate 39 refine okFrom_cut 10 (by decide) (by decide +kernel) ?_
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
