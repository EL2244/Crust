import Refine.Frazil.Statement.View
import Refine.Frazil.Proof.Profile.Served
import Refine.SeedEngine.Proof.Hash
import Refine.SeedEngine.Proof.K.Bytes
import Refine.SeedEngine.Proof.Wire
import Rust.Std.Spec
/-! # Small facts for the calls of view.rs -/
noncomputable section
namespace Refine.Frazil.Proof.View
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.profile (Profile)
open frazil.key (Group)
open Common (Bytes Mat Vec)
open Refine.Mldsa (read Gives)
open _root_.Moulin (Digits phase)

theorem most (W : Words64) : Usize.max = 2 ^ 64 - 1 := by rw [Usize.max, Usize.numBits, UScalarTy.numBits, W]
theorem low_byte (x : Usize) : [byte (UScalar.cast .U8 x)] = le 1 x.val := by
  rw [← le_one, UScalar.cast_val_eq, ← le_mod 1 x.val]; rfl
theorem two_bytes (x : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 x)).val = le 2 x.val := by
  rw [u16_to_le, UScalar.cast_val_eq]; exact le_mod 2 x.val
theorem four_bytes (x : Usize) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 x)).val = le 4 x.val := by
  rw [u32_to_le, UScalar.cast_val_eq]; exact le_mod 4 x.val
theorem sizes {p : Profile} (h : Served p) : late p < p.t.val ∧ p.t.val ≤ 21 ∧ 1 ≤ late p := by have := h.sizes; have := h.late_eq; omega
theorem is_three (p : Profile) :
    profile.Form.Insts.CoreCmpPartialEqForm.eq p.form .Three ⦃ r => (r = true ↔ Three p) ⦄ := by
  unfold Three
  cases p.form <;> simp [profile.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, profile.Form.read_discriminant]
theorem first_part : Array.index_usize profile.PLACES 0#usize = ok 1280#usize := by
  unfold profile.PLACES; rfl
theorem lanes_val {p : Profile} (h : Tabled p) : Profile.lanes p ⦃ r => r.val = lanes p ⦄ := lanes_on h
theorem bundles_val {p : Profile} (h : Tabled p) : Profile.bundles p ⦃ r => r.val = bundles p ∧ r.val ≤ 1280 ⦄ :=
  spec_mono (bundles_on h) fun r e => ⟨e, by have := h.bundles_le; omega⟩
theorem _root_.Refine.Frazil.GroupOn.mono {R S : Profile → Prop} {g : Group} (h : GroupOn R g) (e : S g.profile) : GroupOn S g :=
  ⟨e, h.t, h.pk, h.tr, h.matrix, h.spare⟩
theorem _root_.Refine.Frazil.ShareOn.mono {R S : Profile → Prop} {sh : key.Share} (h : ShareOn R sh) (e : S sh.group.profile) : ShareOn S sh :=
  ⟨h.group.mono e, h.me, h.vectors⟩
instance {g : Group} : Coe (FitGroup g) (GroupOn Loose g) := ⟨fun h => h.mono h.row.toLoose⟩
instance {g : Group} : Coe (GroupOn Loose g) (GroupOn Served g) := ⟨fun h => h.mono h.row.served⟩
instance {sh : key.Share} : Coe (ShareOn Loose sh) (ShareOn Served sh) := ⟨fun h => h.mono h.group.row.served⟩
instance {sh : key.Share} : Coe (FitShare sh) (ShareOn Loose sh) := ⟨fun h => h.mono h.group.row.toLoose⟩

end Refine.Frazil.Proof.View
