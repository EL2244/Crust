import MoulinTracked.Proof.Lines18.KernTab

namespace MoulinTracked.Proof.Lines18.Kern

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

theorem okB : okFrom l1 tb 400 401 = true := by
  iterate 40 refine okFrom_cut 10 (by decide) (by decide +kernel) ?_
  decide +kernel

end MoulinTracked.Proof.Lines18.Kern
