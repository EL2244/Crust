import MoulinUnaided.Proof.Active.KeysTop
import MoulinUnaided.Proof.Active.KeysPath
import MoulinUnaided.Proof.Played.Engine
import MoulinUnaided.Active.Written
/-! # The theorems on hashes that depend on the public keys -/
namespace MoulinUnaided
open Common.Channels

theorem keys_first_joint : KeysFirst.Joint := KeysFirst.joint_real
theorem keys_first_streams : KeysFirst.Claim := KeysFirst.claim crossed_keys
theorem keys_first_counts : KeysFirst.Counts := KeysFirst.counts
theorem keys_first_tasks : KeysFirst.Tasks := KeysFirst.tasks keys_first_counts written_counts
attribute [local irreducible] Active.game KeysFirst.forgery
theorem keys_first_extends : KeysFirst.Extends := KeysFirst.extending
theorem keys_first_to_scheme : KeysFirst.ToScheme := KeysFirst.toScheme keys_first_streams apart_same_calls named_readers engine_forgets apart_realizes
  (Active.onBoard Joined.noName apart_same_calls) engine_apart_compiles engine_gives joined_translates
theorem keys_first_solvers : KeysFirst.Counted :=
  KeysFirst.counted apart_same_calls engine_apart_moves keys_first_counts crossed_solvers in_use_counts written_counts
theorem keys_first_secure : KeysFirst.Secure := KeysFirst.secure keys_first_to_scheme keys_first_solvers (composes Moulin.IdealSigner.secure_classical)
theorem keys_first_numbers : KeysFirst.Figure := KeysFirst.figure keys_first_to_scheme keys_first_solvers (composes Moulin.IdealSigner.secure_classical)
  real_numbers written_priced written_rises crossed_numbers keys_first_counts keys_first_tasks
theorem keys_first_passes : KeysFirst.Played.Passes := KeysFirst.Played.passes engine_forgets named_readers EngineWire.Played.plays
theorem keys_first_meets : KeysFirst.Played.Meets := KeysFirst.Played.meets
theorem keys_first_merged : KeysFirst.Played.Merged := KeysFirst.Played.merged
end MoulinUnaided
