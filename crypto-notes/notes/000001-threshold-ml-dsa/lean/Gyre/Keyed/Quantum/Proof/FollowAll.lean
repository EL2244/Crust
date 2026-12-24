import Gyre.Keyed.Quantum.Proof.FollowFlat
import Gyre.Keyed.Quantum.Proof.FollowQuiet
import Gyre.Keyed.Quantum.Proof.FollowTwice
import Gyre.Keyed.Quantum.Proof.FollowStart
import Gyre.Keyed.Quantum.Proof.FollowDisclose
import Gyre.Keyed.Quantum.Proof.FollowTest
import Gyre.Keyed.Quantum.Proof.FollowTake
import Gyre.Keyed.Quantum.Proof.FollowRelease
import Gyre.Keyed.Quantum.Proof.FollowEnds
/-! # Follows, from the steps of all moves -/
namespace Gyre.Keyed.Typed.Lifted
theorem follows_of_parts (parts : Step.Parts) : Follows :=
  follows ⟨step_reads, step_quiet, step_start, step_deal, step_test, parts, step_sums, step_coin, step_vouch, pass_mirrors, step_release,
    step_take, step_message, step_vote, step_disclose, ends, step_flattens⟩ kept
end Gyre.Keyed.Typed.Lifted
