import Rust.MoulinMajority.Funs.Open
import Rust.Std.Spec
/-! # The opening of secret columns is that of Fit.open -/
namespace Refine.Moulin
open Aeneas Aeneas.Std Result moulin_core moulin_majority

theorem secret_opened {F : Type} (I : field.Scalar F) (fit : shamir.Fit F) (rows : Slice F) : open.opened I fit rows = (do
    let o ← shamir.Fit.open I fit rows
    match o with
    | none => ok (.Err Abort.Inconsistent)
    | some values => ok (.Ok values)) := by
  unfold open.opened shamir.Fit.open
  rw [bind_assoc]
  refine congrArg _ (funext fun ⟨v, m⟩ => ?_)
  have new : secret.Secret.new (alloc.vec.Vec.Insts.Moulin_coreSecretWipe I.zeroizeDefaultIsZeroesInst) v = ok v := rfl
  cases m <;> simp only [uncurry_apply_pair, new, core.mem.drop, bind_tc_ok, core.option.Option.is_none, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, if_true, if_false]
end Refine.Moulin
