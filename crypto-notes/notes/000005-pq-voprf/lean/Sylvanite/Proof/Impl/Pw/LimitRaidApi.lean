import Sylvanite.Spec.Code.Pw.LimitRaidApi
import Sylvanite.Proof.Impl.Pw.LimitRaidPlays
import Sylvanite.Proof.Math.Passwords.RaidLin
import Sylvanite.Proof.Math.Passwords.LinHarden
/-! The hardening games, played through limit.rs on the core's API, are the games of Spec/Passwords against the
adversary behind the layer that keeps the ledgers. -/
open Aeneas Aeneas.Std sylvanite_pw

namespace Sylvanite.Impl.Pw.LimitPlay
open Sylvanite.Pw Final Code
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {T : Type} {J : limit.Ledger T} (S : LedgerSpec J)
  (rate : quota.Rate) {zero : T} (hz : S.view zero = fun _ => 0) (u t₀ t₁ : ℕ)

include hz

theorem rogue_limited_code (win : ∀ {K St}, Harden.Shop K St → Bool) (hg : (Harden.rogue X.shapes win).Linear) :
    X.Behind N (onRogue X J rate zero u t₀ t₁ win) (Harden.rogue X.shapes win) (Harden.rogueFront (rateV rate) u t₀ t₁) :=
  X.behind N hg (fun O => ⟨_, @rogue_follows O (X.hs O) _ _ _ _ _ _ (X.spec O) J S rate zero hz u t₀ t₁ win⟩)
    fun _ _ => by constructor <;> simp only [onRogue, rogue, HardenPlay.rogue]

theorem binding_limited_code :
    X.Behind N (onRogue X J rate zero u t₀ t₁ fun s => (Harden.binding X.shapes).judge (SK := Unit) () s)
      (Harden.binding X.shapes) (Harden.rogueFront (rateV rate) u t₀ t₁) :=
  rogue_limited_code X N S rate hz u t₀ t₁ _ (Harden.binding_linear _)
theorem denying_limited_code :
    X.Behind N (onRogue X J rate zero u t₀ t₁ fun s => (Harden.denying X.shapes).judge (SK := Unit) () s)
      (Harden.denying X.shapes) (Harden.rogueFront (rateV rate) u t₀ t₁) :=
  rogue_limited_code X N S rate hz u t₀ t₁ _ (Harden.denying_linear _)

variable [Raid.Channel]

theorem raid_limited_code {α} (rates b) (win : ∀ {K St SK}, α → Raid.Site K St SK → Prop)
    (hg : (Raid.raid X.shapes (ratesV rates) b win).Linear) :
    X.Behind N (onRaid X J rate zero u t₀ t₁ rates b false (Raid.raid X.shapes (ratesV rates) b win) id)
      (Raid.raid X.shapes (ratesV rates) b win) (Raid.front X.shapes (rateV rate) u t₀ t₁) :=
  X.behind N hg (fun O => by
    have := @raid_follows O (X.hs O) _ _ _ _ _ _ (X.spec O) J S rate zero hz u t₀ t₁ _ (X.tame O) rates _ b false win
    have k : ∀ {cg} {g g' : Game Raid.Op Raid.Op.Ans α} {F : Front _ _ (Timed Raid.Op u t₀ t₁) (·.1.Ans)}, g = g' → (∃ R, Follows ((X.coins O).ans X.hard) cg (Game.through (α := α) g F) R) →
      ∃ R, Follows ((X.coins O).ans X.hard) cg (g'.through F) R := fun e => e ▸ id
    exact k (Raid.raidD_false X.shapes (ratesV rates) b win) ⟨_, this⟩)
    fun _ _ => by constructor <;> simp only [onRaid, raid, RaidPlay.raid]

end Sylvanite.Impl.Pw.LimitPlay
