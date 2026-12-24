import Sylvanite.Spec.Lemmas.Math.Final.ClientVerif
import Sylvanite.Spec.Lemmas.Math.Final.ClientLim
import Sylvanite.Spec.Lemmas.Math.Oracle.Hidden
import Sylvanite.Spec.Final.Batch
/-! What the client theorems need, collected in one structure. -/
open ENNReal
namespace Sylvanite.Final.Scheme
open Model Cl Privacy
variable {Q : Type} {R : Q → Type} {Leak : Type}
/-- What the client theorems need. `cL`, `cB`, `cF` bound the hash queries of a load, of Blind and
of Finalize, real or simulated, and `cV` those of the function of a key. -/
structure ClientHyp (S : Scheme Q R Leak) (X : S.ClientSim) (M : Model Q R)
    (ok : (∀ q, R q) → Prop) (good : Bytes → Bytes → Comp Q R Bool) (cL cB cF cV : ℕ)
    (εs : ℕ → ℕ → ℕ → ℕ → ℝ≥0∞) (εk : ℕ → ℕ → ℝ≥0∞) : Prop where
  avg : M.Pointwise ok
  keys : ∀ H, ok H → S.KeyLaws H
  sim : ∀ H, ok H → SimLaws X H ∧ X.Names H ∧ X.Width H
  costs : S.ClientCosts cL cB cF
  costsX : ∀ e, (S.simulated X e).ClientCosts cL cB cF
  fn : ∀ pk r t x, (S.fn pk r t x).QBound cV
  simCore : S.SimCore X M εs
  keyCore : S.KeyCore M good εk

end Sylvanite.Final.Scheme
