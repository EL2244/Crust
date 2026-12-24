import Rime.Proof.Lemmas.Renyi.NumMills

open Real

namespace Rime.Lemmas.Hybrids.TN
open Rime.Lemmas.RenyiNumbers (phi phi_pos)

lemma phi_anti {k k' : ℝ} (h0 : 0 ≤ k') (h : k' ≤ k) : phi k ≤ phi k' := by
  unfold phi
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith

end Rime.Lemmas.Hybrids.TN
