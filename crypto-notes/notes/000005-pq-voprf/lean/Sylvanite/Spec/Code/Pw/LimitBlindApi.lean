import Sylvanite.Spec.Code.Pw.LimitBlindPlay
import Sylvanite.Spec.Passwords.OprfTermsQ
import Sylvanite.Spec.Uc.QWrap
import Sylvanite.Spec.Passwords.Uses
import Sylvanite.Spec.Lemmas.Math.Passwords.ArgonDefs
import Sylvanite.Spec.Code.Pw.JoinedMore
/-! The games against a malicious service on limit.rs and the core's API, and the claims as bounds on that code. -/
open ENNReal
namespace Sylvanite.Impl.Pw.LimitBlind
open Sylvanite.Pw Final Final.Model Code Harden
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {L : Type} {J : sylvanite_pw.limit.Ledger L}
  (rate : sylvanite_pw.quota.Rate) (zero : L) (u t₀ t₁ : ℕ)
variable (J) in
noncomputable def onBlind (d : Option Bytes) (b : Bool) (O : Bytes → Block) :=
  @LimitPlay.blind (X.hs O).toHasher _ _ _ _ _ (X.host O) ((X.coins O).ans X.hard) J rate zero u t₀ t₁ b d

variable (o : Oprf M (Option Bool)) (work : Budget → ℕ) (δ : ℕ → ℝ≥0∞)

variable (J) in
/-- `Oblivious` and `Unveiled` for the games on limit.rs. -/
structure OnCode : Prop where
  oblivious : ∀ A b T O, o.Covers (Blind.weights.timed u t₀ t₁) b T A →
    let c := onBlind X J rate zero u t₀ t₁ none
    let A' := (blindFront (rateV rate) u t₀ t₁).adv ((c false O).clip A)
    gap (wins N (c false) A) (wins N (c true) A) ≤ o.at' Blind.weights b T (oblivious X.shapes false) A' +
      o.at' Blind.weights b T (oblivious X.shapes true) A' + δ (work b)
  unveiled : ∀ d A b T O, d.length = 32 → o.Covers (Blind.weights.timed u t₀ t₁) b T A →
    Calls A (Sum.elim (·.1.renames) fun _ => 0) 0 →
    let c := onBlind X J rate zero u t₀ t₁ (some d)
    let A' := (blindFront (rateV rate) u t₀ t₁).adv ((c false O).clip A)
    gap (wins N (c false) A) (wins N (c true) A) ≤ o.at' Blind.weights b T (unveiled X.shapes d false) A' +
      o.at' Blind.weights b T (unveiled X.shapes d true) A' + δ (work b)

end Sylvanite.Impl.Pw.LimitBlind
