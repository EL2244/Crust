import Sylvanite.Spec.Code.Pw.YardSealedOff
import Sylvanite.Spec.Code.Pw.YardLiveKit
import Sylvanite.Spec.Code.Pw.LimitPlay
/-! Guessing, forging and data keys with offline search, behind honest failure counts. -/
open Aeneas Aeneas.Std sylvanite_pw ENNReal

namespace Sylvanite.Impl.Pw.YardPlay
open Sylvanite.Pw Sylvanite.Pw.Yard Final Final.Model Code
variable [Pw.Raid.Channel] (X : Setting) {M : Model Bytes H} (N : M.Slices) (o : Oprf M (Option Bool)) (work : Budget → ℕ)
  (μ δ : ℕ → ℕ → ℝ≥0∞) (r : Rate) (u t₀ t₁ : ℕ)

/-- `RaidedOffOnCode` and `SealedOffOnCode` with `u` ledgers kept as in `Yard.keeper`, for tenants below 2^20 bytes.
The code never crashes and plays the games of the specification. -/
structure KeptOnCode : Prop where
  guessing : ∀ rates (tenant : Bytes) off g p, tenant.length < 2 ^ 20 →
    let c O := (onGuessingOff X rates tenant off g p O).kept r u t₀ t₁
    let G := guessingOff X.shapes (ratesV rates) tenant off g p
    X.Behind N c G (keeper r u t₀ t₁) ∧ ∀ A b T O, o.Covers (Op.weights.timed u t₀ t₁) b T A →
      let b' := b.aided 2 8
      wins N c A ≤ p + μ (g + 1) (work b') + o.at' Op.weights b T G ((keeper r u t₀ t₁).adv ((c O).clip A)) +
        δ b'.calls (work b') + δ 0 (work b')
  forging : ∀ rates (tenant : Bytes) off g p, tenant.length < 2 ^ 20 →
    let c O := (onForgingOff X rates tenant off g p O).kept r u t₀ t₁
    let G := forgingOff X.shapes (ratesV rates) tenant off g p
    X.Behind N c G (keeper r u t₀ t₁) ∧ ∀ A b T O, o.Covers (Op.weights.timed u t₀ t₁) b T A →
      let b' := b.aided 2 8
      wins N c A ≤ p + μ g (work b') + o.at' Op.weights b T G ((keeper r u t₀ t₁).adv ((c O).clip A)) +
        δ b'.calls (work b') + δ 0 (work b')
  sealed : ∀ rates (tenant : Bytes) tested off g p, tenant.length < 2 ^ 20 →
    let c x O := (onSealedOff X rates tenant tested off g p x O).kept r u t₀ t₁
    let G := sealedOff X.shapes (ratesV rates) tenant tested off g p
    (∀ x, X.Behind N (c x) (G x) (keeper r u t₀ t₁)) ∧ ∀ A b T O, o.Covers (Op.weights.timed u t₀ t₁) b T A →
      let A' := (keeper r u t₀ t₁).adv ((c false O).clip A)
      let b' := b.aided 2 8
      gap (wins N (c false) A) (wins N (c true) A) ≤ p + μ g (work b') + o.at' Op.weights b T (G false) A' +
        o.at' Op.weights b T (G true) A' + δ b'.calls (work b') + 2 * δ 0 (work b')

end Sylvanite.Impl.Pw.YardPlay
