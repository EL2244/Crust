import Refine.SeedEngine.Proof.Clmul.Product
import Rust.SeedEngine.Funs.K
/-! # The crate clmul -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine

theorem Gaps.gen_pow : gen ^ 256 = gen ^ 10 + gen ^ 5 + gen ^ 2 + 1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 256 + Polynomial.X ^ 10 + Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial (ZMod 2))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one] at h
  have h' : gen ^ 256 + gen ^ 10 + gen ^ 5 + gen ^ 2 + 1 = 0 := h
  linear_combination h' - (gen ^ 10 + gen ^ 5 + gen ^ 2 + 1) * (CharTwo.two_eq_zero (R := K))

@[step] theorem product_spec (a b : Array U64 4#usize) : clmul.product a b ⦃ r => poly r.val = poly a.val * poly b.val ⦄ :=
  Gaps.product_spec _ a b
theorem Gaps.productK_spec (a b : Array U64 4#usize) : clmul.soft.product a b ⦃ r => sumK r = elK a * elK b ⦄ := Gaps.product_spec _ a b
@[step] theorem reduce_spec (p : Array U64 8#usize) : clmul.reduce p ⦃ r => elK r = sumK p ⦄ := Gaps.reduce_spec _ Gaps.gen_pow p
theorem Gaps.soft_times_spec (a b : Array U64 4#usize) : clmul.soft.times a b ⦃ r => elK r = elK a * elK b ⦄ := by
  unfold clmul.soft.times
  step with Gaps.productK_spec as ⟨p, hp⟩
  exact spec_mono (Proof.reduce_spec p) fun r hr => hr.trans hp
theorem Gaps.soft_square_spec (a : Array U64 4#usize) : clmul.soft.square a ⦃ r => elK r = elK a ^ 2 ⦄ := by
  unfold clmul.soft.square
  step with Gaps.squares_spec gen as ⟨p, hp⟩
  exact spec_mono (Proof.reduce_spec p) fun r hr => hr.trans hp
@[step] theorem times_spec (a b : Array U64 4#usize) : clmul.times a b ⦃ r => elK r = elK a * elK b ⦄ := Gaps.soft_times_spec a b
@[step] theorem square_spec (a : Array U64 4#usize) : clmul.square a ⦃ r => elK r = elK a ^ 2 ⦄ := Gaps.soft_square_spec a
theorem clmul_holds : Clmul := fun a b p => ⟨product_spec a b, reduce_spec p, times_spec a b, square_spec a⟩

end Refine.SeedEngine.Proof
