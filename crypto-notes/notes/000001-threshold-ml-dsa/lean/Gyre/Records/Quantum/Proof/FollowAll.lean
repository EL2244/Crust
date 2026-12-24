import Gyre.Records.Quantum.Proof.FollowFlat
import Gyre.Records.Quantum.Proof.FollowQuiet
import Gyre.Records.Quantum.Proof.FollowTwice
import Gyre.Records.Quantum.Proof.FollowStart
import Gyre.Records.Quantum.Proof.FollowDisclose
import Gyre.Records.Quantum.Proof.FollowTest
import Gyre.Records.Quantum.Proof.FollowParts
import Gyre.Records.Quantum.Proof.FollowTake
import Gyre.Records.Quantum.Proof.FollowGift
import Gyre.Records.Quantum.Proof.FollowReceive
import Gyre.Records.Quantum.Proof.FollowEnds
import Gyre.Records.Quantum.Proof.KeptDeal
/-! # Follows, from the steps of all moves -/
namespace Gyre.Records.Typed.Lifted
theorem follows : Follows :=
  follows_of ⟨step_reads, step_quiet, step_start, step_receive, step_deal, step_test, step_parts, step_sums, step_coin, step_vouch, pass_mirrors,
    step_release, step_take, step_message, step_vote, step_disclose, ends, step_flattens⟩ kept
end Gyre.Records.Typed.Lifted
