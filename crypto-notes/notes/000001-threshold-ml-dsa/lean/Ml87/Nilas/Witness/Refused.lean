import Ml87.Nilas.Proof.SentTop
import Ml87.Nilas.Witness.Count
-- A copy of `Nilas.Witness.Refused` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The game on responses can be won -/
noncomputable section
namespace Nilas.Sent.Witness
open Nilas Common ShortLived Classical Function Nilas.Plan Nilas.Split Nilas.LateSteps Nilas.Count Nilas.Sent
variable {P : Params} {I : SigScheme Bytes fun _ => Out}
/-- If the identity scheme binds nothing, an adversary that asks no party wins for sure. -/
theorem canBeWon (P : Params) (h2 : 2 ≤ P.T) (h : P.T ≤ 128) :
    1 ≤ Sent.chance P Nilas.Witness.lax 1 (Leak.quiet P Nilas.Witness.lax (Nilas.Witness.forger P)) :=
  (Count.Witness.canBeWon P h2 h).ge.trans (Sent.covers_all P _ 1 _).2
end Nilas.Sent.Witness
