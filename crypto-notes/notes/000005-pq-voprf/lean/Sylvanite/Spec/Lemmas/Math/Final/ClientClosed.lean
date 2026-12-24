import Sylvanite.Spec.Lemmas.Math.Final.ClientMain
import Sylvanite.Spec.Math.Final.TransferVia
/-! The cores for a scheme in a model reached through a translation, with their query bounds and losses. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model
open Sylvanite.Comp hiding pure
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {Leak : Type} {M : Model Q R} {ι : ∀ q, Comp Q R (R' q)}
  {S : Scheme Q' R' Leak} {X : S.ClientSim}
/-- The cores for `S` in `M.via ι`. A load, a session and a Finalize count for `l`, `s` and `f`
hash queries; `ρ` is the loss per session. -/
structure Closed (M : Model Q R) (ι : ∀ q, Comp Q R (R' q)) (S : Scheme Q' R' Leak) (X : S.ClientSim)
    (good : Bytes → Bytes → Comp Q' R' Bool) (l s f v : ℕ) (ρ : ℝ≥0∞) (fs fk : ℕ → ℝ≥0∞) : Prop where
  up : ∃ j : ∀ q, Comp Q' R' (R q), (∀ q, (j q).subst ι = ask q) ∧ ∀ q, (j q).QBound 1
  hyp : ∃ ok cL cB cF cV εs εk, ClientHyp S X (M.via ι) ok good cL cB cF cV εs εk ∧
    cL ≤ l ∧ cB ≤ s ∧ cF ≤ f ∧ S.nOut * cV ≤ v ∧
    (∀ qH qL qS qF T, qH + l * qL + s * qS + f * qF ≤ T → εs qH qL qS qF ≤ qS * ρ + fs T) ∧
    ∀ qH qL T, qH + l * qL ≤ T → εk qH qL ≤ fk T

end Sylvanite.Final.Scheme
