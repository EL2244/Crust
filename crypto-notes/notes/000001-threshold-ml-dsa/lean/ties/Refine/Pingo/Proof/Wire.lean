import Refine.Pingo.Proof.Wire.Reader
import Refine.Pingo.Proof.Wire.Masked
/-! # Messages as bytes -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
theorem reads : Reads :=
  ⟨reader_new_spec, fun _ _ h => ⟨take_spec h, array_spec h, number_spec' h, score_spec h, field_spec' h, done_spec h⟩⟩
theorem packs : Packs := fun hw w _ h2 => ⟨fun x out hx hl => pack_spec hw w h2 x out hx hl, fun b n hn => unpack_spec hw w h2 b n hn⟩
theorem packsMasked : PacksMasked := fun hw m e hm h =>
  ⟨masked_len_spec hw m e hm h,
    fun v hv => ⟨masked_fit_spec v m e h hv.ge, fun out fit hl => pack_masked_spec hw v m e out hm h hv fit hl⟩,
    fun b => unpack_masked_spec hw b m e hm h⟩
theorem getF_iff (b : Bytes) (x : F) (h : b.length = 32) : getF b = some x ↔ b = putF x := by
  unfold getF putF
  constructor
  · intro e
    split_ifs at e with c
    cases e
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt c, ← h, le_number]
  · rintro rfl
    have : x.val < prime := ZMod.val_lt x
    have e : number (le 32 x.val) = x.val := by rw [number_le]; exact Nat.mod_eq_of_lt (this.trans (by norm_num [prime]))
    rw [e, if_pos this, ZMod.natCast_zmod_val]
theorem oneForm : OneForm := fun w b => ⟨getBits_iff w b, getSigned_iff w b, getF_iff b⟩
theorem encodings : Encodings := ⟨reads, packs, packsMasked, oneForm⟩

end Refine.Pingo
