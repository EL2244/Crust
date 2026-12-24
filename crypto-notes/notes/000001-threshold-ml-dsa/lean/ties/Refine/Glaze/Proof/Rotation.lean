import Refine.Glaze.Proof.Rotation.Apply
import Refine.Glaze.Proof.Rotation.Rounded
/-! # The rotation -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

theorem expand_runs (hw : Words64) (s : Slice U8) (i k : Usize) (hs : s.length = 64) :
    Runs (rotation.Rotation.expand s i k) (Rotation.expand cshake (bytes s.val) i.val k.val) fun r y => rotOf r = y :=
  Rotation.expand_spec hw s i k hs
theorem expand_range {H} {s : Bytes} {i k r} (hs : s.length = 64) (h : Rotation.expand H s i k = some r) : ranges.rotation r :=
  Rotation.expand_in hs h
theorem rounded_spec (hw : Words64) (r) (h : ranges.rotation (rotOf r)) :
    rotation.Rotation.rounded r ⦃ v => ints v.val = Rotation.matrix cshake (rotOf r) ⦄ := Rotation.rounded_matrix hw r h
theorem matrix_length (H r) : (Rotation.matrix H r).length = 257 * 257 := Rotation.matrix_length' H r
theorem apply_spec (r) (y : Slice I128) (h : ranges.rotation (rotOf r)) (hy : y.length = 257) (hn : sq (ints y.val) ≤ 2 ^ 168) :
    rotation.Rotation.apply r y ⦃ v => ints v.val = Rotation.apply (rotOf r) (ints y.val) ⦄ := Rotation.apply_code r y h hy hn
theorem apply_le (r y) (h : ranges.rotation r) (hy : y.length = 257) (hn : sq y ≤ 2 ^ 168) :
    (Rotation.apply r y).length = 257 ∧ sq (Rotation.apply r y) ≤ 2 ^ 169 := Rotation.apply_short r y h hy hn

theorem expands : Expands := fun hw s i k hs => by
  have := expand_runs hw s i k hs
  cases e : Rotation.expand cshake (bytes s.val) i.val k.val with
  | none => rwa [e] at this
  | some y => rw [e] at this; exact spec_mono this fun r hr => ⟨hr, expand_range (by simpa using hs) e⟩
theorem applies : Applies := fun r y h hy hn =>
  spec_mono (apply_spec r y h hy hn) fun v hv => ⟨hv, by rw [hv]; exact Rotation.apply_near _ _ h (by simpa using hy)⟩
theorem rounds : Rounds := fun hw r h =>
  spec_mono (rounded_spec hw r h) fun v hv => ⟨hv, fun i j => by rw [hv]; exact Rotation.matrix_near _ _ h i j⟩
theorem stretches : Stretches := Rotation.stretches

end Refine.Glaze
