import LowerBounds.Looks.Statement
/-! # The least factor of sharings with exact sums

The model is that of `LowerBounds.Looks`, whose claim `ClaimExact` bounds the mean variance of a value from below by `𝓕`.

* `ClaimAttained`: some sharing attains the bound, so `𝓕` is the least factor.
* `ClaimOrder`: `𝓕` is 1 where all parties sign, never falls as parties join at a fixed `T`, and stays under 4.

**What lies outside.** The limits of `LowerBounds.Looks` hold here too. The sharing that attains the bound is dealt, with real weights
and one dimension for each coalition. That it can be written as replicated pieces is not stated. -/
namespace LowerBounds.Looks.Least

/-- **The bound is attained.** The values of each set sum to the key, the key has the deviation 1 given each view, and the
mean variance of a value is `𝓕`. -/
def ClaimAttained : Prop :=
  ∀ (N T : ℕ) (S : Sets N T) (i : Fin N), i ∈ S.1 → ∃ X : Sharing (Vec N T) N T,
    (∀ S', X.miss S' = 0) ∧ (∀ U, Metric.infDist X.key (X.view U) = 1) ∧ X.mean = factor S i

/-- **The order**: `1 = 𝓕(T, T) ≤ 𝓕(T, N) ≤ 𝓕(T, N + 1) < 4`. -/
def ClaimOrder : Prop :=
  ∀ (N T : ℕ) (S : Sets N T) (S' : Sets (N + 1) T) (i : Fin N) (i' : Fin (N + 1)), i ∈ S.1 → i' ∈ S'.1 →
    (N = T → factor S i = 1) ∧ 1 ≤ factor S i ∧ factor S i ≤ factor S' i' ∧ factor S' i' < 4

end LowerBounds.Looks.Least
