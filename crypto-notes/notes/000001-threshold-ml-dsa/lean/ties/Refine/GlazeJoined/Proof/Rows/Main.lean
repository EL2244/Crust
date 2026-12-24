import Refine.GlazeJoined.Proof.Rows.Table
/-! # The rows -/
namespace Refine.GlazeJoined.RowsProof

theorem rows_hold : RowsHold := ⟨formed_spec, fun _ h => ⟨follows_spec h, record_spec h⟩, by decide +kernel⟩

end Refine.GlazeJoined.RowsProof
