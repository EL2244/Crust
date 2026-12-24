import Refine.SeedEngine.Proof.CheckBits.Base
/-! # The calls that wipe return -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Bits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Finset Refine.SeedEngine.Proof

theorem each_ok {Z : Type} (f : Z → Result Z) (hf : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) : zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons a l ih =>
    unfold zeroize.each
    exact spec_bind (hf a) fun _ _ => spec_bind ih fun _ _ => by simp
theorem wipe_vec {Z : Type} (i : zeroize.Zeroize Z) (hf : ∀ x, i.zeroize x ⦃ _ => True ⦄) (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize i v ⦃ _ => True ⦄ :=
  spec_bind (each_ok _ hf _) fun _ _ => by simp
theorem wipe_array {Z : Type} {N : Usize} (i : zeroize.Zeroize Z) (hf : ∀ x, i.zeroize x ⦃ _ => True ⦄) (v : Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize i v ⦃ _ => True ⦄ :=
  spec_bind (each_ok _ hf _) fun _ _ => by simp
theorem wipe_K (x : k.K) : (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes).zeroize x ⦃ _ => True ⦄ :=
  spec_mono defaultK_spec fun _ _ => trivial
theorem wipe_wide (x : k.Wide) : (zeroize.Zeroize.Blanket k.Wide.Insts.ZeroizeDefaultIsZeroes).zeroize x ⦃ _ => True ⦄ :=
  spec_mono defaultWide_spec fun _ _ => trivial
theorem wipe_Ks {N : Usize} (v : Array k.K N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := wipe_array _ wipe_K v
theorem wipe_wides {N : Usize} (v : Array k.Wide N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket k.Wide.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  wipe_array _ wipe_wide v
theorem wipe_rows {N L : Usize} (v : Array (Array k.K L) N) : Array.Insts.ZeroizeZeroize.zeroize
    (Array.Insts.ZeroizeZeroize L (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes)) v ⦃ _ => True ⦄ :=
  wipe_array _ (fun a => wipe_Ks a) v
theorem wipe_vecK (v : alloc.vec.Vec k.K) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket k.K.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ :=
  wipe_vec _ wipe_K v
theorem cloneK (a : k.K) : k.K.Insts.CoreCloneClone.clone a = ok a := rfl

end Refine.SeedEngine.Batch.Proof.Bits
