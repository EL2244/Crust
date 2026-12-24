import Refine.GlazeLasting.Statement.Params
import Refine.GlazeLasting.Proof.Session.Base
/-! # The calls of params.rs -/
namespace Refine.GlazeLasting
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze_lasting

theorem Params.claim : Params.Claim := by
  have e (l : List U8) : bytes l = [1, 32, 11] ↔ l = [1#u8, 32#u8, 11#u8] := by
    rw [show ([1, 32, 11] : Common.Bytes) = bytes [1#u8, 32#u8, 11#u8] by decide]; exact bytes_injective.eq_iff
  refine ⟨spec_mono (rank_spec _) fun r h => by rw [h, late_eq]; rfl, spec_mono (digit_spec _) fun r h => by rw [h, late_eq]; rfl, keyed_spec, dealt_spec, rows_spec,
    spec_mono form_bytes_spec fun r h => (e _).2 h, fun b => spec_mono (form_read_spec b) fun r h => by simp only [h, e], fun s a b => ?_⟩
  exact spec_mono (product_bits_spec s (by omega) (by omega)) fun r h => by rw [h, bits_eq a]

end Refine.GlazeLasting
