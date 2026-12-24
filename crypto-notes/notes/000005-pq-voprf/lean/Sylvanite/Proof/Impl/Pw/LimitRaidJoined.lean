import Sylvanite.Spec.Code.Pw.LimitRaidJoined
import Sylvanite.Proof.Impl.Pw.LimitRaidApi
import Sylvanite.Proof.Impl.Pw.Joined
import Sylvanite.Spec.Passwords.LimitClaims
/-! The undenied claim of LimitClaims as a bound on the code that calls limit.rs (`undenied`). -/
open ENNReal sylvanite_pw
namespace Sylvanite.Impl.Pw.LimitPlay
open Sylvanite.Pw Final Code
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {L : Type} (J : limit.Ledger L) (rate : quota.Rate) (zero : L)
  (u t₀ t₁ : ℕ) (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞) (counted : Bool)

variable {J zero o work μ δ counted} (S : LedgerSpec J) (hz : S.view zero = fun _ => 0)
include hz

theorem undenied (c : Harden.Limited X.played X.shapes o (rateV rate) u t₀ t₁) : Undenied X N J rate zero u t₀ t₁ o :=
  fun A b T O h => ((denying_limited_code X N S rate hz u t₀ t₁ A).1 O true).trans_le (c _ b T (covers_of (clip_cost _) h))

end Sylvanite.Impl.Pw.LimitPlay
