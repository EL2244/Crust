import Sylvanite.Spec.Code.Pw.LimitMoreJoined
import Sylvanite.Proof.Math.Passwords.LimitHarden
import Sylvanite.Proof.Impl.Pw.LimitRaidApi
import Sylvanite.Proof.Impl.Pw.Joined
import Sylvanite.Proof.Impl.Pw.Clip
/-! The service's quota on the code that calls limit.rs. -/
open ENNReal Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.LimitPlay
open Sylvanite.Pw Sylvanite.Pw.Raid Final Final.Model Code
variable [Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices) {T : Type} (J : limit.Ledger T)
  (rate : quota.Rate) (zero : T) (u t₀ t₁ : ℕ) (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞)
  (counted : Bool)

variable {J zero o work μ δ counted} (S : LedgerSpec J) (hz : S.view zero = fun _ => 0)
include hz
theorem rationed (hM : ∀ O, (N.slice O).Pointwise (· = O)) : Rationed X N J rate zero u t₀ t₁ := fun r x => by
  refine ⟨fun P => raid_limited_code X N S rate hz u t₀ t₁ r x _ (raid_linear _ _ _ _ fun _ _ _ _ _ => .rfl), fun A O z hr => ?_⟩
  rw [(raid_limited_code X N S rate hz u t₀ t₁ r x _ (raid_linear _ _ _ _ fun _ _ _ _ _ => .rfl) A).2 O, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨_ | _, m, rfl⟩
  exacts [hr rfl, m (quota_holds _ _ _ (hM O) x _)]

end Sylvanite.Impl.Pw.LimitPlay
