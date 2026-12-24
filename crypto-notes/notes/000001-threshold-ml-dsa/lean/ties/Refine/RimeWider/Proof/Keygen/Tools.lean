import Refine.RimeWider.Proof.Keygen.Base
/-! # The operator ? on results -/
noncomputable section
namespace Refine.RimeWider.Trying
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

variable {α β : Type}
theorem then_ok {a : α} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result β}
    {post : β → Prop} (h : f (.Continue a) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Ok a : Res α) >>= f) ⦃ post ⦄ := by
  rwa [show core.result.Result.Insts.CoreOpsTry.branch (.Ok a : Res α) = ok (.Continue a) from rfl, bind_tc_ok]
theorem then_err {e : Abort} {f : core.ops.control_flow.ControlFlow (core.result.Result core.convert.Infallible Abort) α → Result β}
    {post : β → Prop} (h : f (.Break (.Err e)) ⦃ post ⦄) :
    (core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) >>= f) ⦃ post ⦄ := by
  rwa [show core.result.Result.Insts.CoreOpsTry.branch (.Err e : Res α) = ok (.Break (.Err e)) from rfl, bind_tc_ok]
theorem leave {e : Abort} {post : Res β → Prop} (h : post (.Err e)) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual β (core.convert.FromSame Abort) (.Err e)
      ⦃ post ⦄ := by
  simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] using h
end Refine.RimeWider.Trying
