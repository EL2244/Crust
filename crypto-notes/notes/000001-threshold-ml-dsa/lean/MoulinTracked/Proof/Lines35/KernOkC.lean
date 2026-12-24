import MoulinTracked.Proof.Lines35.KernTab

namespace MoulinTracked.Proof.Lines35.Kern

set_option maxRecDepth 100000

theorem okC : okFrom l1 tb 600 149 = true := by
  iterate 14 refine okFrom_cut 10 (by decide) (by decide +kernel) ?_
  decide +kernel

end MoulinTracked.Proof.Lines35.Kern
