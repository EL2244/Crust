import RangeKeys.Statement.Tight
import RangeKeys.Proof.Plan
/-! # The two facts on `toMany` -/
noncomputable section
namespace RangeKeys.Tight
open Common ShortLived RangeKeys.Lists

/-- The last hop, with all sessions as the target. -/
def Together : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : RangeKeys.Adversary G) (u : ℕ), (∀ i, Lists.Names asked (𝒜 i) u) →
  (idealGame E true).chance 𝒜 ≤ Many.chance G.signer u (toMany E 𝒜)
/-- The gains and the output of `toMany`. -/
def ManyCounts : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : RangeKeys.Adversary G) n m (v : Rules), RangeKeys.Asks 𝒜 n m →
  v.Bounds RangeKeys.Move.isHash 𝒜 → (v.under (max · 2) (G.extra w n m)).Bounds Many.Move.isHash (toMany E 𝒜) ∧
    ∀ a, Leaves (·.2.2.length ≤ m) (toMany E 𝒜 a)
end RangeKeys.Tight
