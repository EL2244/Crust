import MoulinUnaided.Proof.OneKey.MadeTop
import MoulinUnaided.Proof.OneKey.Counts
import MoulinUnaided.Proof.OneKey.Handles
import MoulinUnaided.Proof.OneKey.Made
import MoulinUnaided.Proof.KeyChain.Top
import MoulinUnaided.JoinedReal.Main
/-! # The theorems on unaided Moulin under one key for each pair -/
namespace MoulinUnaided

theorem one_key_to_scheme : OneKey.ToScheme := OneKey.toScheme (OneKey.onBoard Joined.noName) OneKey.asking whole_to_scheme
theorem one_key_counts : OneKey.Counted := OneKey.counted
theorem one_key_draws : OneKey.Draws := OneKey.draws
theorem one_key_secure : OneKey.Secure := OneKey.secure one_key_to_scheme one_key_counts (composes Moulin.IdealSigner.secure_classical)
theorem one_key_numbers : OneKey.Figure :=
  OneKey.figure_of one_key_to_scheme one_key_counts (composes Moulin.IdealSigner.secure_classical) real_numbers
theorem same_key : OneKey.SameKey := OneKey.sameKey
theorem one_handle : OneKey.OneHandle := OneKey.oneHandle
theorem key_chain : KeyChain.Claim := KeyChain.claim_of Common.Channels.pair_keys
theorem key_counts : KeyChain.Counts := KeyChain.counts_of Common.Channels.many_keys
theorem made_keys_to_random : MadeKeys.ToRandom := MadeKeys.toRandom key_chain
theorem made_keys_moves : MadeKeys.SameMoves := MadeKeys.sameMoves
theorem made_keys_secure : MadeKeys.Secure :=
  MadeKeys.secure made_keys_to_random one_key_to_scheme one_key_counts (composes Moulin.IdealSigner.secure_classical)
theorem made_keys_numbers : MadeKeys.Figure := MadeKeys.figure made_keys_to_random one_key_numbers
end MoulinUnaided
