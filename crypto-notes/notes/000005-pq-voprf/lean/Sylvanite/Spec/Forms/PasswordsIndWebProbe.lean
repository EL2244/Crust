import Sylvanite.Spec.Forms.PasswordsCode
import Sylvanite.Spec.Forms.PasswordsNoted
import Sylvanite.Spec.Traced.PwMarked.Defs
import Sylvanite.Spec.Lemmas.Traced.MarksTokens
import Sylvanite.Spec.Code.Tokens.MachineView
import Sylvanite.Spec.Traced.PasswordsLimit
import Sylvanite.Spec.Passwords.OprfTermsFree
import Sylvanite.Spec.Code.Pw.WebProbe
/-!
The work `probeWork` and the bounds `probeRom` and `probeQrom` of the claim on decoy handles.

What the decoy handle gives: checks and changes do not show whether a name that nobody logs in to has a record, to an
adversary that saw no earlier message under its handle and cannot enrol the name, unless the record's key is live but no
longer current (Spec/Passwords/WebProbe.lean). Behind the quota of an honest service this holds once the charge under
the handle has refilled (Spec/Passwords/WebProbeQuota.lean). The adversary sees every action but `Retired`, which `Door`
counts and shows as `Denied`. Answers for such a name while reads of the store fail are refused, and a conflict counts
as a pass. Blinding is not used. P192T and V192T, no computational assumption; no traces or Keccak-f. The work counts
hash queries and 2^40 for each call.
-/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Pw.Probe Impl Impl.Pw Impl.Code ENNReal

def probeWork (b : Budget) : ℕ := b.hash + 2 ^ 40 * b.calls
noncomputable def probeRom (T : ℕ) : ℝ≥0∞ := 2 * (T / 2 ^ 256)
noncomputable def probeQrom (T : ℕ) : ℝ≥0∞ := 2 * (T / 2 ^ 126 + 1 / 2 ^ 256)

end Sylvanite.Headline
