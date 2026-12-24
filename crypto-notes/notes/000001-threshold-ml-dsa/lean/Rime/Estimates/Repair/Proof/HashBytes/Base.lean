import Rime.Estimates.Proof.HashBytes.Base
import Rime.Estimates.Repair.Proof.HashBytes.Code
noncomputable section
namespace Rime.Estimates.Repair.Encoding
open Rime.Estimates.Encoding
open Function Shared.Games Finset
export Rime.Encoding (wrapBytes bytes_length bytes_inj le16_length le16_inj le64_length le64_inj flat_len flat_inj each_eq each_len framed_inj frame_eq frame_head frame_parts setNo_map digs_inj digs_len flatKeys_inj wide_len wide_inj wraps_inj members_inj params_inj)
export Rime.Estimates.Encoding (setNo_inj party_inj)
theorem heads_apart : ∀ i < 35, (padded (head i)).length = 64 ∧ ∀ j < 35, padded (head i) = padded (head j) → i = j := by
  decide +kernel
end Rime.Estimates.Repair.Encoding
