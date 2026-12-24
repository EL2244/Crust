import Refine.Frazil.Proof.Commit.Send
import Refine.Frazil.Proof.Commit.Seeds
import Refine.Frazil.Proof.Commit.Add
import Refine.Frazil.Proof.Commit.Chains
/-! # The claims on Commit -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open Common (Bytes Vec)
variable [X : Ext]

theorem commits_holds : Commits := fun _ hX => ⟨fun p a j => sent_bytes_on p a j hX.words, commit_seed_spec, seeds_spec,
  fun sh layer g nonces fresh out _ _ => commit_send_spec hX sh layer g nonces fresh out⟩
theorem sums_holds : Sums := fun _ hX => commit_add_spec hX.words

end Refine.Frazil.Proof
