import Refine.MoulinMajorityFull.Proof.Class
import Rust.MoulinMajorityFull.Funs.Dist
open moulin_majority_full.dist moulin_majority_full.hadamard
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

@[step] theorem dist_block_spec : BLOCK ⦃ r => r.val = 11264 ⦄ := by
  unfold BLOCK ORDER
  step*
  · unfold PALEY SYLVESTER; scalar_tac
  · rw [r_post]; unfold PALEY SYLVESTER; simp
@[step] theorem dist_attempts_spec : ATTEMPTS ⦃ r => r.val = 4 ⦄ := by
  unfold ATTEMPTS
  step*
  · unfold COORDINATES; simp
  · rw [r_post, i_post]; unfold COORDINATES; simp
@[step] theorem dist_top_bits_spec : TOP_BITS ⦃ r => r.val = 7 ⦄ := by
  unfold TOP_BITS
  step*
  all_goals have hi := usize_of_u32 i_post
  · rw [hi]; unfold CELL_LOG CANDIDATE_BITS; simp
  · rw [r_post, hi]; unfold CELL_LOG CANDIDATE_BITS; simp
end Refine.MoulinMajorityFull
