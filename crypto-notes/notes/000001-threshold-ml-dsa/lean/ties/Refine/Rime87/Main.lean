import Refine.Rime87.Statement
import Refine.Rime87.Proof.Top
import Refine.Rime87.Proof.GameTop
import Refine.Rime87.Proof.GameQuantum
import Refine.Rime87.Proof.AdaptiveTop
import Refine.Rime87.Proof.Bound
import Refine.Rime87.Proof.Bodies
import Refine.Rime87.Proof.CombineModel
import Refine.Rime87.Proof.Determined
import Refine.Rime87.Proof.Follows
import Refine.Rime87.Proof.Judged
import Refine.Rime87.Witness.Adaptive
import Refine.Rime87.Witness.AdaptiveForges
import Refine.Rime87.Witness.Reach
import Refine.Rime87.Witness.Whole
import Refine.Rime87.Witness.Stock
import Refine.Rime87.Witness.Forges
/-! # The crate rime computes the model of Rime at ML-DSA-87 -/
namespace Rime.Mldsa87.MaskedForm.Tie
/-- The calls give the model's replies, states and refusals. A win against the code is a win in the model's game, so Rime's
static and adaptive bounds hold for the code on random oracles, under wanted attempts for the weak win alone. The hashes and ML-DSA-87 are the standards',
within the crate mldsa's bounds on loops. -/
theorem refines : Claim :=
  ⟨⟨refines_calls, ⟨carries_of refines_calls, follows, bounded_of (carries_of refines_calls), lifts, exact_of (carries_of refines_calls),
    exactNamedRnd_of (carries_of refines_calls)⟩, unique, judged, Combine.assembles, determined, Adaptive.claim refines_calls⟩,
    optioned, bodies_meet⟩
/-- The laws on outside calls can be met. In each mode honest parties and the coordinator run from key generation to a
signature of each signer set, also in the order for two signers. In the game on random tables, an honest session on fixed
recovery data ends in a signature from its responses with a chance above zero. -/
theorem witness : (∀ [Form], Witness.Met) ∧ Witness.Whole.Runs ∧ ∀ [Shown], Witness.Reach.Runs :=
  ⟨Witness.met, Witness.Whole.runs refines_calls, Witness.Reach.runs refines_calls⟩
/-- The premises of the bounds, but for Rarely, hold with the bodies of F and of the identity keys' ML-DSA-87, and controls win the static and the adaptive game on the code. -/
theorem premisesMet : (∀ [Form], (∀ [Shown], Witness.Stocked) ∧ Witness.Fitted) ∧ (∀ [Shown], Witness.Forges.Wins) ∧ Witness.Forges.Adaptive.Wins :=
  ⟨⟨Witness.stocked bodies_meet, Witness.fitted bodies_meet⟩, Witness.Forges.wins (@refines_calls Witness.Forges.mode),
    Witness.Forges.Adaptive.wins (@refines_calls Witness.Forges.mode)⟩
end Rime.Mldsa87.MaskedForm.Tie
