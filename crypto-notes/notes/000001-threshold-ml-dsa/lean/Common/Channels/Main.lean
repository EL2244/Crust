import Common.Channels.Proof.Assemble
import Common.Channels.Proof.Prf
import Common.Channels.Proof.Running
import Common.Channels.Proof.Pads
import Common.Channels.Proof.Commit
import Common.Channels.Proof.Exchanged
import Common.Channels.Proof.Bound
import Common.Channels.Proof.SameCalls
/-! # The theorems on channels -/
namespace Common.Channels

theorem realizes : Realizes := realizes_of_core fun _ _ _ _ _ _ E => coreBound E
theorem forgeries : Forgeries := forgeries_of realizes
theorem exchanged_keys : Exchanged := exchanged_of realizes
theorem same_calls : SameCalls := sameCalls
theorem pads : Pads.Claim := Pads.claim
theorem commitments : Commit.Claim := Commit.claim
theorem many_keys : ManyKeys := manyKeys
theorem running_digest : Running := running
theorem guesses_figure : Figure := figure
theorem pair_keys : PairKeys := pairKeys
end Common.Channels
