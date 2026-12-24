import Sylvanite.Spec.Code.Pw.LimitRaidApi
import Sylvanite.Spec.Code.Pw.Joined
import Sylvanite.Spec.Passwords.LimitClaims
/-!
The claims `Undenied` and `Bound`, for the judges `Harden.denying` and `Harden.binding`, as bounds on the code that
calls limit.rs.
-/
open ENNReal sylvanite_pw
namespace Sylvanite.Impl.Pw.LimitPlay
open Sylvanite.Pw Final Code
variable (X : Setting) {M : Model Bytes H} (N : M.Slices) {L : Type} (J : limit.Ledger L) (rate : quota.Rate) (zero : L)
  (u t₀ t₁ : ℕ) (o : Oprf M (Option Bool)) (work : Budget → ℕ) (μ δ : ℕ → ℕ → ℝ≥0∞) (counted : Bool)

def Undenied : Prop := ∀ A b T O, o.Covers (Harden.Rogue.weights.timed u t₀ t₁) b T A →
  let c := onRogue X J rate zero u t₀ t₁ fun s => (Harden.denying X.shapes).judge (SK := Unit) () s
  wins N c A ≤ o.at' Harden.Rogue.weights b T (Harden.denying X.shapes)
    ((Harden.rogueFront (rateV rate) u t₀ t₁).adv ((c O).clip A))

def Bound : Prop := ∀ A b, (Harden.Rogue.weights.timed u t₀ t₁).Bounds A b →
  wins N (onRogue X J rate zero u t₀ t₁ fun s => (Harden.binding X.shapes).judge (SK := Unit) () s) A ≤ δ b.calls (work b)

end Sylvanite.Impl.Pw.LimitPlay
