import Rust.Nilas.Funs
import Rust.Std.Spec
/-! # Wiping returns

Each call of zeroize in the crate returns. The lemmas say nothing of the value that it leaves. -/
namespace Refine.Nilas
open Aeneas Aeneas.Std Aeneas.Std.WP Result

/-- The clearing of each value of the type returns. -/
class Clears {Z : Type} (inst : zeroize.Zeroize Z) : Prop where
  returns : ∀ x, inst.zeroize x ⦃ _ => True ⦄

theorem each_wiped {Z : Type} (f : Z → Result Z) (hf : ∀ x, f x ⦃ _ => True ⦄) (l : List Z) :
    zeroize.each f l ⦃ _ => True ⦄ := by
  induction l with
  | nil => simp [zeroize.each]
  | cons x l ih =>
    obtain ⟨y, hy, -⟩ := spec_imp_exists (hf x)
    obtain ⟨m, hm, -⟩ := spec_imp_exists ih
    simp [zeroize.each, hy, hm]

@[step] theorem array_zeroize_spec {Z : Type} {N : Usize} (inst : zeroize.Zeroize Z) [h : Clears inst] (a : Std.Array Z N) :
    Array.Insts.ZeroizeZeroize.zeroize inst a ⦃ _ => True ⦄ := by
  obtain ⟨m, hm, -⟩ := spec_imp_exists (each_wiped _ h.returns a.val)
  simp [Array.Insts.ZeroizeZeroize.zeroize, hm]

@[step] theorem vec_zeroize_spec {Z : Type} (inst : zeroize.Zeroize Z) [h : Clears inst] (v : alloc.vec.Vec Z) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize inst v ⦃ _ => True ⦄ := by
  obtain ⟨m, hm, -⟩ := spec_imp_exists (each_wiped _ h.returns v.val)
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, hm]

instance : Clears (nilas.zeroize.Zeroize.Blanket nilas.U8.Insts.ZeroizeDefaultIsZeroes) := ⟨fun _ => .ret trivial⟩
instance : Clears (nilas.zeroize.Zeroize.Blanket nilas.U32.Insts.ZeroizeDefaultIsZeroes) := ⟨fun _ => .ret trivial⟩
instance : Clears (nilas.zeroize.Zeroize.Blanket nilas.U128.Insts.ZeroizeDefaultIsZeroes) := ⟨fun _ => .ret trivial⟩
instance : Clears (nilas.zeroize.Zeroize.Blanket nilas.I32.Insts.ZeroizeDefaultIsZeroes) := ⟨fun _ => .ret trivial⟩
instance {Z : Type} (N : Usize) (inst : zeroize.Zeroize Z) [Clears inst] :
    Clears (nilas.Array.Insts.ZeroizeZeroize N inst) := ⟨fun a => array_zeroize_spec inst a⟩

end Refine.Nilas
