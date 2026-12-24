import Sylvanite.Spec.Claims.Calls.Bridge
import Sylvanite.Spec.Claims.Calls.ConstantTime
import Sylvanite.Spec.Claims.Calls.Holder
import Sylvanite.Spec.Claims.Calls.Passwords
import Sylvanite.Spec.Claims.Calls.PasswordsLimit
import Sylvanite.Spec.Claims.Calls.PasswordsPorter
import Sylvanite.Spec.Claims.Calls.PasswordsStrings
import Sylvanite.Spec.Claims.Calls.Shake
import Sylvanite.Spec.Claims.Calls.Sum
import Sylvanite.Spec.Claims.Calls.Tokens
import Sylvanite.Spec.Claims.Calls.TokensCoins
import Sylvanite.Spec.Claims.Calls.TokensDesk
import Sylvanite.Spec.Claims.Calls.TokensOprf
/-! Written by tools/gen/claim_calls.py. -/
namespace Sylvanite.Claim

/-- The calls on secrets for which constant time is claimed. -/
noncomputable def secretCalls : List Calls := List.flatten [
  Leak.Plain.Bridge.calls,
  Leak.Api.calls,
  Leak.Plain.Holder.callsHolder,
  Leak.Pw.calls,
  Leak.Pw.callsLimit,
  Leak.Pw.callsPorter,
  Leak.Pw.callsStrings,
  Leak.Shake.calls,
  Leak.Sum.callsSum,
  Leak.Tokens.calls,
  Leak.Plain.Tokens.callsCoins,
  Leak.Plain.Tokens.callsDesk,
  Leak.Plain.Tokens.callsOprf]

end Sylvanite.Claim
