import Sylvanite.Spec.Forms.PasswordsCode
import Sylvanite.Spec.Forms.PasswordsNoted
import Sylvanite.Spec.Traced.PwMarked.Defs
import Sylvanite.Spec.Lemmas.Traced.MarksTokens
import Sylvanite.Spec.Code.Tokens.MachineView
import Sylvanite.Spec.Traced.PasswordsLimit
import Sylvanite.Spec.Passwords.OprfTermsFree
import Sylvanite.Spec.Passwords.LimitBlind
import Sylvanite.Spec.Code.Pw.AccountJoined
import Sylvanite.Spec.Passwords.WebProbe
/-!
The error term `accountErr` of the claim on accounts: the hash's terms for `q` calls (two for each step) and work `T`.

The claim. For code/pw/src/porter.rs (P192T, V192T; no computational assumption) the view of service, network and the
web server's callers is simulated from a leakage in which a handle is the pseudonym of its account until the next
change of password, across moves too. Untried names and untried passwords stay hidden. The view holds no record and no
data key, and a data key that a change keeps shows neither in messages nor in verdicts. Unlinkability across changes is
not claimed. Accounts never enrolled can be exchanged. Accounts with a pending change can be exchanged only if the caller
delays and shuffles changes, which `Door::finish` does not do; their leakage takes at most 6 values if they were given
the same passwords, wait to set the same one and have no move pending (`Unsplit` has the exact conditions). A malicious
service can break both exchanges at no cost. A verdict is hidden only if reads of the store are not seen and nothing
that caller or user does next (move, retry) depends on the result. The game keeps one renewal per account.
`Retired` is read as a denial, as `Door` answers it (trusted). The decoy secret stays secret and is never lost, there is
no restart, the ledger's entries come from the adversary, and time is not shown. The games are the observational and
interactive ones of Spec/Ind. Definitions: Spec/Passwords/{Web,Account,AccountInd,AccountClaims,PorterCode,AccountCode}.lean.
-/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Pw.Harden Pw.Account Impl Impl.Pw Impl.Code ENNReal
set_option maxRecDepth 8000

/-- The hash's terms for `q` calls (two for each step) and work `T`. -/
noncomputable def accountErr (e : ℕ → ℕ → ℝ≥0∞) (q T : ℕ) : ℝ≥0∞ := e q T + (e 0 T + (q : ℝ≥0∞) ^ 2 / 2 ^ 256)

end Sylvanite.Headline
