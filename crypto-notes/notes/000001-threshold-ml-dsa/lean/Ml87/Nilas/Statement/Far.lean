import Ml87.Nilas.Statement.FewU
import Ml87.Nilas.Statement.LeakQuantum
-- A copy of `Nilas.Statement.Far` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas at the rows, for each count of classical calls

`AtRows` and its forms stop at `2^128` calls of the oracles, under the levels that the estimates give. Here `N` bounds the calls, from
`2^64` to `2^256`. The terms for the hashes are under `2^-159` at `N = 2^170` and `2^-109` at `N = 2^200`, and pass 1 near `2^255`. By estimate, a search among challenges puts the terms for SelfTargetMSIS near `U N / 2^258`, over 1 from about `2^218` calls at `2^40` Offers, and in Theorem B near `R n N / 2^258`. The further term
of Theorem B is under `2^-93` at `N = 2^200` for 25 identity keys. The games, reductions and limits are those of the forms at `2^128`. -/
noncomputable section
namespace Nilas.Far
open Common ShortLived

/-- The terms for collisions, guessed openings and set points, for at most `2^40` Offers. -/
def hashes (N : ℕ) : ℝ := N ^ 2 / 2 ^ 510 + N / 2 ^ 330
/-- **Theorem A.** -/
def AtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m N : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Counted _ _ 𝒜 q qS U m → calls (rowParams w T) n q qS m (2 * L + 4) ≤ N → 2 ^ 64 ≤ N → N ≤ 2 ^ 256 → U ≤ 2 ^ 40 →
  chance _ _ n 𝒜 ≤ outer w T L n 𝒜 m + 1.004 * lattice w T L n U 𝒜 + hashes N
/-- **Theorem A when runs leak.** -/
def LeakAtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m N : ℕ) (𝒜 : Leak.Adversary (rowParams w T) (stock L)),
  Leak.Moves _ _ 𝒜 qS U m → (∀ i, (𝒜 i).Calls Leak.Call.isOracle q) →
  calls (rowParams w T) n (q + Leak.extra (rowParams w T) qS (2 * L + 4)) (2 * qS + n) m (2 * L + 4) ≤ N → 2 ^ 64 ≤ N →
  N ≤ 2 ^ 256 → U ≤ 2 ^ 40 →
  Leak.chance _ _ n 𝒜 ≤ Leak.outside _ _ n m 𝒜 + 1.004 * Leak.lattice w T L n U 𝒜 + hashes N
/-- **Theorem B**, for a verifier whose list holds no key more than `R` times. -/
def AtRowsFew : Prop := ∀ w ∈ rows, ∀ (T L n R q qS V m N : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Counted _ _ 𝒜 q qS V m → calls (rowParams w T) n q qS m (2 * L + 4) ≤ N → 2 ^ 64 ≤ N → N ≤ 2 ^ 256 → V ≤ 2 ^ 40 →
  U.chanceFew _ _ R n 𝒜 ≤ outer w T L n (U.few R 𝒜) m + (1 + 1 / 2 ^ 23) * U.lattice w T L n R V (U.few R 𝒜) + hashes N +
    R * n / 2 ^ 149 + n * N ^ 2 / 2 ^ 498
end Nilas.Far
