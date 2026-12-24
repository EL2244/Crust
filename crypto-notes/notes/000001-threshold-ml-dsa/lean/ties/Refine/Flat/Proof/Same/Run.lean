import Refine.Flat.Proof.Same.E
import Refine.Flat.Proof.Agrees
import Rust.FlatVerify.Funs.Run
import Rust.FlatVerify.Funs.Pins
/-! # Joined results, and small facts on classes -/
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Refine.Flat aggregate_flat_verify

theorem paired_eq {A B : Type} (a : core.result.Result A Refusal) (b : core.result.Result B Refusal) :
    run.paired a b = ok (match a, b with
      | .Ok x, .Ok y => .Ok (x, y)
      | .Ok _, .Err e => .Err e
      | .Err e, _ => .Err e) := by
  unfold run.paired
  cases a <;> cases b <;> simp only [branch_ok, branch_err, residual_err, bind_tc_ok]
theorem refused_err {α : Type} (e : Refusal) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual α Refused.Insts.CoreConvertFromRefusal
      (.Err e) = ok (.Err (.Proof e)) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
    Refused.Insts.CoreConvertFromRefusal.from]
theorem form_half (f : pins.Form) : pins.Form.Insts.CoreCmpPartialEqForm.eq f .Half = ok (match f with | .Half => true | .Whole => false) := by
  cases f <;> simp [pins.Form.Insts.CoreCmpPartialEqForm.eq, read_discriminant, pins.Form.read_discriminant]
theorem digested_eq (p : pins.Pin) : p.digested = ok (match p.digest with | .Absent => false | _ => true) := by
  unfold pins.Pin.digested
  cases p.digest <;> simp

end Refine.Flat.Code
