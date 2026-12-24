import Refine.GyreHelpedBatch.Statement.Room
import Rust.Std.Spec
/-! # The translated move of a list is its model -/
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust

theorem each_returns {T : Type} {f : T → Result T} (h : ∀ x, f x ⦃ _ => True ⦄) : ∀ l : List T, zeroize.each f l ⦃ _ => True ⦄
  | [] => (WP.spec_ok _).2 trivial
  | x :: l => by
    unfold zeroize.each
    exact WP.spec_bind (h x) fun _ _ => WP.spec_bind (each_returns h l) fun _ _ => (WP.spec_ok _).2 trivial
theorem rooms_hold : Rooms := by
  intro X T c z v more least hc cl zz
  obtain ⟨n, e, hn⟩ := WP.spec_imp_exists hc
  obtain ⟨i2, e2, h2⟩ := WP.spec_imp_exists (Usize.sub_spec (x := n) (y := v.len) (by simpa using hn))
  obtain ⟨_, e3, -⟩ := WP.spec_imp_exists (each_returns zz v.val)
  unfold gyre_helped_room.shows.make_room gyre_helped.shows.make_room gyre_helped_room.alloc.vec.Vec.capacity
  simp only [e, e2, bind_tc_ok]
  by_cases big : v.val.length + more.val ≤ Usize.max
  · obtain ⟨i4, e4, -⟩ := WP.spec_imp_exists (Usize.add_spec (x := v.len) (y := more) (by simpa using big))
    simp only [e4, bind_tc_ok]
    split
    · obtain ⟨i5, e5, -⟩ := WP.spec_imp_exists (core.cmp.Ord.max.trait_default_Usize.spec least i4)
      obtain ⟨w, e6, hw⟩ := WP.spec_imp_exists (extend_spec' c.cloneInst cl (alloc.vec.Vec.with_capacity T i5) v.deref
        (by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref] using v.property))
      simp only [e5, e6, alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, e3, bind_tc_ok]
      congr 1
      exact alloc.vec.Vec.ext _ _ (by simpa [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref] using hw)
    · rfl
  · rw [if_pos (by scalar_tac)]
    have e4 : (v.len + more : Result Usize) = fail .integerOverflow := by
      show UScalar.add _ _ = _
      unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
      rw [dif_neg (by simp only [UScalar.check_bounds_eq_inBounds, UScalar.inBounds]; scalar_tac)]
      rfl
    simp only [e4, bind_tc_fail]
end Refine.GyreHelpedBatch
