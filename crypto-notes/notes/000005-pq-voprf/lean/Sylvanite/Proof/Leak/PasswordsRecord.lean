import Sylvanite.Proof.Leak.Passwords
import Sylvanite.Proof.Impl.Pw.Envelope
/-! A lemma on propagating errors: `from_residual` of `.Err e` is `.ok (.Err e)`. -/
open sylvanite_pw sylvanite_core.Shipped Aeneas Aeneas.Std
namespace Sylvanite.Leak.Pw
open Of.sylvanite_pw

theorem err {T} (e : fail.Error) : core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T
    (core.convert.FromSame fail.Error) (.Err e) = .ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

end Sylvanite.Leak.Pw
