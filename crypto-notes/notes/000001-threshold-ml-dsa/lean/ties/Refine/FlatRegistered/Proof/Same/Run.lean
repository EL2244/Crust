-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.E
import Refine.Flat.Proof.Agrees
import Rust.FlatVerifyRegistered.Funs.Run
import Rust.FlatVerifyRegistered.Funs.Pins
/-! # Joined results, and small facts on classes -/
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Refine.Flat aggregate_flat_verify_registered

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

end Refine.FlatRegistered.Code
