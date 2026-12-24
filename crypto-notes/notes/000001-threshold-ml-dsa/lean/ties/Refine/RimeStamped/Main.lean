import Refine.RimeStamped.Statement
import Refine.RimeStamped.Proof.Top
import Refine.RimeStamped.Proof.BatchModel
import Refine.RimeStamped.Proof.Bound
import Refine.RimeStamped.Proof.GameLifts
import Refine.RimeStamped.Proof.GameReads
import Refine.RimeStamped.Witness.Idle
import Refine.RimeStamped.Witness.Reach
import Refine.Rime87.Proof.Bodies
/-! # The crate rime computes the model of Rime's stamped form -/
namespace Rime.Mldsa87.StampedTie
/-- The calls give the model's replies, states and refusals. A win against the code is a win in the outer game, so the static
bound holds for the code on random oracles, within counts that a host must keep and with the limits of Statement/Bound. -/
theorem refines : Claim :=
  ⟨refines_calls, Batch.assembles, carries_of refines_calls, unique, Batch.judged, lifts, bounded_of (carries_of refines_calls) lifts,
    small_of (carries_of refines_calls) lifts, Model.claims, MaskedForm.Tie.bodies_meet⟩
/-- The laws on outside calls can be met. At toy functions honest parties and the coordinator run from key generation to a
signature that verify_stamped accepts, at 2 of 2, 2 of 3 and 3 of 4. In the game on random tables, a signature on an
attempt that both signers answered has a chance above zero. -/
theorem witness : Witness.Met ∧ Witness.Runs ∧ Witness.Reach.Reaches Witness.rowTwo :=
  ⟨Witness.met, Witness.runs refines_calls Batch.assembles, Witness.Reach.runs refines_calls Batch.assembles⟩
/-- The premises of the bound hold with the bodies of F and ML-DSA-87, those of the numbers hold for an idle adversary, and a
control wins both wins of the game on the code. -/
theorem control : Witness.Stocked ∧ Witness.Idle ∧ Witness.Forges.Wins := ⟨Witness.stocked, Witness.idle, Witness.Forges.wins refines_calls⟩
end Rime.Mldsa87.StampedTie
