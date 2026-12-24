import Refine.GlazeLasting.Proof.Use.Streams
import Refine.Glaze.Proof.Draw.Stream
/-! # The stream of a name and a number -/
noncomputable section
namespace Refine.GlazeLasting.Draws
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting
open Mldsa (Gives)
open Glaze (fed_labelled fed_string fed_finish label)

theorem le_cast (k : Usize) : le 4 (UScalar.cast .U32 k).val = le 4 k.val := by
  have e : (UScalar.cast .U32 k).val = k.val % 2 ^ 32 := by simp [UScalar.cast_val_eq]
  rw [e]
  refine List.ext_getElem (by simp) fun i h1 _ => ?_
  have : i < 4 := by simpa using h1
  simp only [le, List.getElem_map, List.getElem_range]
  apply Fin.ext
  simp only [Fin.val_ofNat]
  interval_cases i <;> omega
theorem stream_spec {d key s l} (k : Usize) (hd : DrawsIs d key) (hs : Spells s l) :
    draws.Draws.stream d s k ⦃ r => Gives r (stream key l k.val) 0 ⦄ := by
  unfold draws.Draws.stream
  simp only [lift, bind_tc_ok, moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref]
  refine spec_bind (fed_labelled "glaze-lasting/draw" _ (by simp only [Array.to_slice]; decide) (by decide) (by decide)) fun x hx => ?_
  have ld : (show alloc.vec.Vec U8 from d).val.length = 64 := by rw [← hd.2, ← hd.1, Glaze.text, bytes_length]
  refine spec_bind (fed_string hx _ (by rw [deref_val, ld]; decide)) fun x1 h1 => ?_
  have e : core.str.Str.as_bytes s ⦃ r => bytes r.val = label l ⦄ := (spec_ok _).2 hs.1
  refine spec_bind e fun t ht => ?_
  have lt : t.val.length < 2 ^ 10 := by rw [← bytes_length, ht]; exact hs.2.2
  refine spec_bind (fed_string h1 t (by omega)) fun x2 h2 => ?_
  refine spec_bind (fed_string h2 _ (by simp)) fun x3 h3 => spec_mono (fed_finish h3) fun r hr => ?_
  rw [deref_val, ht, to_slice_val, u32_to_le, le_cast] at hr
  rw [stream, ← hd.1]
  exact hr

end Refine.GlazeLasting.Draws
