import RangeKeys.Statement.Few
/-! # The two facts on the guess of a rank -/
noncomputable section
namespace RangeKeys.Lists
open Common ShortLived Classical Finset Function

/-- A guess among the names costs no more than a guess among the ranks. -/
def Ranks : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : RangeKeys.Adversary G) (u : ℕ), (∀ i, Names asked (𝒜 i) u) →
  ∑ τ, ShortLived.chance G.signer (toOne E 𝒜 τ) ≤ ∑ j ∈ range u, ShortLived.chance G.signer (toRank E 𝒜 j)
/-- The gains and the output of `toRank`. -/
def RankCounts : Prop := ∀ (G : Setting) E w, G.Fit E w → ∀ (𝒜 : RangeKeys.Adversary G) n m (v : Rules), RangeKeys.Asks 𝒜 n m →
  v.Bounds RangeKeys.Move.isHash 𝒜 → ∀ j, (v.under (max · 2) (G.extra w n m)).Bounds ShortLived.Move.isHash (toRank E 𝒜 j) ∧
    ∀ a, Leaves (·.2.length ≤ m) (toRank E 𝒜 j a)
end RangeKeys.Lists
