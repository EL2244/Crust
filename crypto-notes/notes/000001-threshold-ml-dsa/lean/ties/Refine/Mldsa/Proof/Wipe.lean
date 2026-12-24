import Rust.Mldsa.Funs
import Rust.Std.Spec
/-! # Clearing returns

The calls that clear a scratch array return for every array, so a proof steps over them. The cleared value is read by
no later code. -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa

theorem each_returns {Z : Type} (f : Z → Result Z) (hf : ∀ x, ∃ y, f x = ok y) :
    ∀ l : List Z, ∃ m, zeroize.each f l = ok m
  | [] => ⟨_, rfl⟩
  | x :: l => by
    obtain ⟨y, hy⟩ := hf x
    obtain ⟨m, hm⟩ := each_returns f hf l
    exact ⟨⟨y :: m.val, by simp [m.property]⟩, by simp [zeroize.each, hy, hm]⟩

theorem array_zeroize_returns {Z : Type} {N : Usize} (inst : zeroize.Zeroize Z) (hf : ∀ x, ∃ y, inst.zeroize x = ok y)
    (a : Std.Array Z N) : ∃ b, Array.Insts.ZeroizeZeroize.zeroize inst a = ok b := by
  obtain ⟨m, hm⟩ := each_returns inst.zeroize hf a.val
  exact ⟨.from m.val (m.property.trans a.property), by simp [Array.Insts.ZeroizeZeroize.zeroize, hm]⟩

theorem u32_returns (x : U32) : ∃ y, (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes).zeroize x = ok y :=
  ⟨_, rfl⟩
theorem u64_returns (x : U64) : ∃ y, (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes).zeroize x = ok y :=
  ⟨_, rfl⟩

@[step] theorem zeroize_u32_spec {N : Usize} (a : Std.Array U32 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := array_zeroize_returns _ u32_returns a
  rw [hb]; exact (spec_ok _).2 trivial
@[step] theorem zeroize_u64_spec {N : Usize} (a : Std.Array U64 N) :
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) a ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := array_zeroize_returns _ u64_returns a
  rw [hb]; exact (spec_ok _).2 trivial
@[step] theorem zeroize_polys_spec {N : Usize} (a : Std.Array (Std.Array U32 256#usize) N) :
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 256#usize
      (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ := by
  obtain ⟨b, hb⟩ := array_zeroize_returns (Array.Insts.ZeroizeZeroize 256#usize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
    (fun x => array_zeroize_returns _ u32_returns x) a
  rw [hb]; exact (spec_ok _).2 trivial

end Refine.Mldsa
