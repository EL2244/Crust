import Ml87.Pingo.Proof.Base.Coin.CoinSpec
import Ml87.Pingo.Statement.Base.Coin
-- A copy of `Pingo.Coin.Statement.Lack`, cut to what is used here.
/-! # Pingo: the lack (Lemma 9 (d) of proofs/pingo.md) -/
noncomputable section
namespace Pingo.Coin
open Common Finset Classical
open scoped ENNReal



/-- **Lemma 9 (d).** On `𝒲`, `Υ_∞ ≤ Υ + lack`. The lack has mass at most `(1 + ε)(δ⁺(m⁺) + δ⁻(m⁻))`, and at least `1 - ε` times
this sum. The function `δ⁺` is nondecreasing, and `δ⁻` is nonincreasing. -/
def Lack : Prop := ∀ (r : Row) (p : PMF ℤ),
  (∀ top bottom : ℤ,
    (∀ v, r.v0 - top ≤ v → v < r.v1 - bottom → upsilonInf p v ≤ r.upsilon p v + r.lack p top bottom v) ∧
    ∑' v, r.lack p top bottom v ≤ ENNReal.ofReal (1 + eps) * (r.deltaPlus p top + r.deltaMinus p bottom) ∧
    ENNReal.ofReal (1 - eps) * (r.deltaPlus p top + r.deltaMinus p bottom) ≤ ∑' v, r.lack p top bottom v) ∧
  Monotone (r.deltaPlus p) ∧ Antitone (r.deltaMinus p)

end Pingo.Coin
