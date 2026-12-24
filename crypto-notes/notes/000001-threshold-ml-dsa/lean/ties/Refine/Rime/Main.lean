import Refine.Rime.Statement
import Refine.Rime.Proof.Top
import Refine.Rime.Proof.GameTop
import Refine.Rime.Proof.GameQuantum
import Refine.Rime.Proof.AdaptiveTop
import Refine.Rime.Proof.Bound
import Refine.Rime.Proof.Bodies
import Refine.Rime.Proof.CombineModel
import Refine.Rime.Proof.Determined
import Refine.Rime.Proof.Follows
import Refine.Rime.Proof.Judged
import Refine.Rime.Proof.Written
import Refine.Rime.Witness.Adaptive
import Refine.Rime.Witness.AdaptiveForges
import Refine.Rime.Witness.Reach
import Refine.Rime.Witness.Whole
import Refine.Rime.Witness.Stock
import Refine.Rime.Witness.Forges
/-! # The crate rime computes the model of Rime -/
namespace Rime.Tie
private theorem free [Form] (h : Form.bound = false) : Refines := have : Free := ⟨h⟩; refines_calls
/-- The calls give the model's replies, states and refusals. A win against the code is a win in the model's game, so Rime's
static and adaptive bounds hold for the code on random oracles, under wanted attempts for the weak win alone. The hashes and ML-DSA-87 are the standards',
within the crate mldsa's bounds on loops. -/
theorem refines : Claim :=
  ⟨fun h => have : Free := ⟨h⟩; ⟨refines_calls, carries_of refines_calls, unique, follows, judged, bounded_of (carries_of refines_calls), lifts, exact_of (carries_of refines_calls),
    exactNamedRnd_of (carries_of refines_calls), Combine.assembles, determined, Adaptive.claim refines_calls⟩,
    counted, optioned, bodies_meet⟩
/-- A description is written only on keys of the right length, and then holds them in order. -/
theorem sized : KeysSized ∧ Written := ⟨keys_sized, @keys_written Witness.Forges.mode⟩
/-- The laws on outside calls can be met. In each mode honest parties and the coordinator run from key generation to a
signature of each signer set, also in the order for two signers. In the game on random tables, an honest session on fixed
recovery data ends in a signature from its responses with a chance above zero. -/
theorem witness : (∀ [Form], Witness.Met) ∧ Witness.Whole.Runs ∧ Witness.Reach.Runs :=
  ⟨Witness.met, Witness.Whole.runs free, Witness.Reach.runs free⟩
/-- The premises of the bounds, but for GivesUp, hold with the bodies of F and ML-DSA-87, the static ones at 3 of 5, and controls win the static and the adaptive game on the code. -/
theorem premisesMet : (∀ [Form], Witness.Stocked ∧ Witness.Fitted) ∧ Witness.Forges.Wins ∧ Witness.Forges.Adaptive.Wins :=
  ⟨⟨Witness.stocked bodies_meet, Witness.fitted bodies_meet⟩, Witness.Forges.wins (@free Witness.Forges.mode rfl),
    Witness.Forges.Adaptive.wins (@free Witness.Forges.mode rfl)⟩
end Rime.Tie
