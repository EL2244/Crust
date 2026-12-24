import Proof.Top.Frames.avx2
import Proof.Top.Frames.avx512y
import Proof.Top.Frames.avx512
import Proof.Top.Frames.zen
import Proof.Top.Frames.neon
import Proof.Top.Frames.sha3
import Proof.Top.Frames.v2
import Proof.Top.Frames.apple
import Proof.Top.Frames.portable
/-! # The stack of the C code of each target -/
namespace PQ.Frames
open NistP.Edge
open Top (linked)

theorem all :
    (∀ e ∈ [("avx2", Text.avx2), ("avx512y", Text.avx512y), ("avx512", Text.avx512), ("zen", Text.zen), ("neon", Text.neon), ("sha3", Text.sha3),
      ("v2", Text.v2), ("apple", Text.apple)], Below (linked e.2) (fun _ => 528) e.1 (Text.cleared.map promised)) ∧
    Below Port.library (fun _ => 128) "portable" Text.cleared := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨avx2_frames, avx512y_frames, avx512_frames, zen_frames, neon_frames, sha3_frames, v2_frames, apple_frames⟩, portable_frames⟩

end PQ.Frames
