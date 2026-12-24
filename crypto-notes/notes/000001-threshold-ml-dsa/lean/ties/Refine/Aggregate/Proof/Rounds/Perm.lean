import Refine.Aggregate.Proof.Abs
import Refine.Aggregate.Proof.Std
import Rust.AggregateVerify.Funs.AggregateHashSrcFrame
open Aggregate.Iop.CompileOuter aggregate_verify.aggregate_hash aggregate_verify.aggregate_hash.frame
namespace Refine.Aggregate.Rounds
open Aeneas Aeneas.Std Result ControlFlow Aggregate.Iop aggregate_verify

@[step] theorem root_tree_spec (level : Usize) (h : level.val < 64) :
    outer_tree level ⦃ t => byte t = treeOf level.val ⦄ := by
  unfold outer_tree frame.C1 frame.LEVEL_0 treeOf
  step
  split
  · rename_i e
    rw [WP.spec_ok, e]; rfl
  · have e : level.val ≠ 0 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have : j.val = level.val := by rw [hj, UScalar.cast_val_eq]; simp; omega
    step as ⟨t, ht⟩
    rw [if_neg e]
    exact Fin.ext (by rw [byte_val]; simp; omega)

end Refine.Aggregate.Rounds
