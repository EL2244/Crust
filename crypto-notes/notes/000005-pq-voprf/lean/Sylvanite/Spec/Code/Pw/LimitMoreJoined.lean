import Sylvanite.Spec.Passwords.LimitClaims
import Sylvanite.Spec.Passwords.OprfTermsQ
import Sylvanite.Spec.Uc.QWrap
import Sylvanite.Spec.Passwords.Uses
import Sylvanite.Spec.Lemmas.Math.Passwords.ArgonDefs
import Sylvanite.Spec.Code.Pw.LimitRaidApi
import Sylvanite.Spec.Code.Pw.JoinedMore
/-! The service's quota on the code. -/
open ENNReal Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.LimitPlay
open Sylvanite.Pw Sylvanite.Pw.Raid Final Final.Model Code
variable [Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices) {T : Type} (J : limit.Ledger T)
  (rate : quota.Rate) (zero : T) (u t₀ t₁ : ℕ) (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞)
  (counted : Bool)

/-- The code plays the raid behind the ledgers, for every verdict on the list of evaluations and their times, and the service
evaluates no more than its quota allows. -/
def Rationed : Prop := ∀ rates x,
  let g (win : ∀ {K St SK}, Site K St SK → Prop) := Raid.raid X.shapes (ratesV rates) x fun (_ : Unit) s => win s
  let c (win : ∀ {K St SK}, Site K St SK → Prop) := onRaid X J rate zero u t₀ t₁ rates x false (g @win) id
  (∀ P : List (Harden.Ask × ℕ) → Prop, X.Behind N (c fun s => P s.calls) (g fun s => P s.calls) (front X.shapes (rateV rate) u t₀ t₁)) ∧
  ∀ A, Never N (c fun s => ¬ s.Metered (ratesV rates)) A

end Sylvanite.Impl.Pw.LimitPlay
