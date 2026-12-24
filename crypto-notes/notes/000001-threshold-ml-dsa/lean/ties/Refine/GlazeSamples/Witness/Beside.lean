import Refine.GlazeSamples.Proof.Beside
/-! # Some bytes hold messages, and some do not -/
namespace Refine.GlazeSamples.Beside
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples
open GlazeJoined.Pool (framed)

/-- The text reads two messages, one of them empty, and refuses a further byte and a missing one. With words of 64 bits the code finds two spans in these bytes. -/
theorem met : framed 2 [1, 0, 7, 0, 0] = some [[7], []] ∧ framed 2 [1, 0, 7, 0, 0, 0] = none ∧ framed 2 [1, 0, 7, 0] = none ∧
    (Glaze.Words64 → ∃ (b : Slice U8) (v : alloc.vec.Vec (Usize × Usize)), bytes b.val = [1, 0, 7, 0, 0] ∧ beside.spans b 2#usize = ok (some v) ∧ v.val.length = 2) := by
  have e : framed 2 [1, 0, 7, 0, 0] = some [[7], []] := by decide +kernel
  refine ⟨e, by decide +kernel, by decide +kernel, fun w => ?_⟩
  let b : Slice U8 := (Array.make 5#usize [1#u8, 0#u8, 7#u8, 0#u8, 0#u8]).to_slice
  have hb : bytes b.val = [1, 0, 7, 0, 0] := by simp only [b, Array.val_to_slice, Array.make_val]; decide
  obtain ⟨o, run, h1, h2⟩ := spec_imp_exists ((claim w).spans b 2#usize (by simp [b]))
  rw [hb, show (2#usize).val = 2 from rfl, e] at h1
  cases o with
  | none => cases h1
  | some v => exact ⟨b, v, hb, run, (h2 v rfl).1⟩

end Refine.GlazeSamples.Beside
