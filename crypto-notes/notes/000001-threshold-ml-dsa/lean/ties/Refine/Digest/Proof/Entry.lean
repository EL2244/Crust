import Refine.Digest.Proof.Matrix
import Refine.Digest.Statement.Entry

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_digest _root_.Digest

theorem entryAt : EntryAt := by
  refine ⟨fun m G h => (WP.spec_ok _).2 h, fun i => ⟨fun hi => ?_, ?_⟩⟩
  · obtain ⟨t, c, u, e⟩ := exists_place (256 * i) (by omega)
    exact ⟨t, c, by omega⟩
  · rintro ⟨t, c, rfl⟩
    have := number_lt t
    have := c.isLt
    omega

end Refine.Digest
