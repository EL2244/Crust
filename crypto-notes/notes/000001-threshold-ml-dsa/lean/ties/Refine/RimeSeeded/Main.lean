import Refine.RimeSeeded.Statement
import Refine.RimeSeeded.Proof.Top
import Refine.RimeSeeded.Proof.GameTop
import Refine.RimeSeeded.Proof.Unique
import Refine.RimeSeeded.Witness.Whole
import Refine.RimeSeeded.Witness.Forges
import Refine.Rime.Proof.Bodies
/-! # The crate rime computes the model of Rime with keys from seeds and repair -/
namespace Rime.Tie.Seeded
/-- On keys of suite 7, and of suite 11 up to five parties, with no option, the calls meet the claims of Statement, and the
model's static bounds on forgery hold for the game on these calls, with the limits of Statement/Bound. -/
theorem refines : Claim := ⟨refines_calls, assembles, judged, Play.expanded, unique,
  have c := Play.carries_of refines_calls
  ⟨c, Play.bounded_of c, Play.boundedNamedRnd_of c, Play.lifts, Play.exact_of c, Play.exactNamedRnd_of c⟩⟩
/-- The laws on outside calls can be met. At toy functions honest parties run from key generation to a signature, repair
each place, and sign with the new device. -/
theorem witness : Witness.Met ∧ Witness.Whole := ⟨Witness.met, Witness.whole refines_calls⟩
/-- The premises on the game hold at each row with the bodies of KMACXOF256 and ML-DSA-87, and a control wins the game. -/
theorem premisesMet : Witness.Stocked ∧ Witness.Forges.Wins := ⟨Witness.stocked bodies_meet, Witness.Forges.wins refines_calls⟩
end Rime.Tie.Seeded
