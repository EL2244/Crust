import Refine.PingoHelped.Proof.Plans.Lists
import Refine.PingoHelped.Proof.Plans.Bytes
import Refine.PingoHelped.Proof.Plans.Builds
import Refine.PingoHelped.Proof.Plans.Covers
/-! # Rows and plans -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)

theorem listed : Listed := fun _ _ _ h hv => have r := hv.rowed
  ⟨bytes_at h hv.fine (by have := hv.parted.1; unfold Line.count at this; simp only [Plan.row] at r; split_ifs at this <;> omega), all_at h r.2.2.1,
    named_eq h, turns_at h, open_eq h, widest_at h (by omega), level_at h hv, seeded_at h hv, pieces_at h hv, rests_at h hv, active_eq h r.2.2.1,
    approving_eq h r.2.2.1, lists_spec h.1, lcm_spec h.1 hv.fine, scale_spec h.1 hv.fine⟩
theorem oneHead : OneHead := one_head
theorem readsPlan : ReadsPlan := fun hw => reads_of hw (fun _ _ h f l => bytes_at h f l) tables builds

end Refine.PingoHelped
