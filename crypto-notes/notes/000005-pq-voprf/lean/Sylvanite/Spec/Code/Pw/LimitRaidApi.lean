import Sylvanite.Spec.Code.Pw.LimitRaidPlay
import Sylvanite.Spec.Passwords.RaidClaims
import Sylvanite.Spec.Math.Passwords.RaidLin
/-! The hardening games through limit.rs on the core's API: `onRogue`, and `onRaid` with the verdict of a game. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.LimitPlay
open Sylvanite.Pw Final Code
variable (X : Setting) {T : Type} {J : limit.Ledger T} (rate : quota.Rate) {zero : T} (u t₀ t₁ : ℕ)
variable (J zero) in
noncomputable def onRogue (win : ∀ {K St}, Harden.Shop K St → Bool) (O : Bytes → Block) :=
  @rogue (X.hs O).toHasher _ _ _ _ _ (X.host O) ((X.coins O).ans X.hard) J rate zero u t₀ t₁ win

variable (J zero) in
/-- The code game with the verdict of `g`. -/
noncomputable def onRaid [Raid.Channel] {α} (rates b drift) (g : Game Raid.Op Raid.Op.Ans α)
    (f : ∀ {K St SK}, Raid.Site K St SK → g.σ K St SK) (O : Bytes → Block) :=
  @raid (X.hs O).toHasher _ _ _ _ _ (X.host O) ((X.coins O).ans X.hard) J rate zero u t₀ t₁ _ _ rates b drift
    fun a s => g.judge a (f s)

end Sylvanite.Impl.Pw.LimitPlay
