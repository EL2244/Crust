import Rime.Proof.Lemmas.Renyi.NumDefs
import Rime.Proof.Lemmas.Renyi.Resp
open Rime.Lemmas.RenyiNumbers

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Rime.Lemmas.Renyi

theorem ps_bridge (t : ℝ) : Resp.ps t = ps t := by
  unfold Resp.ps ps Resp.phi; rw [phi_eq]

end Rime.Lemmas.Renyi
