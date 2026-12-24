import Nilas.Statement.Count
import Nilas.Statement.Rows
/-! # Approvals counted at Answer, at the rows of the specification with ML-DSA-65 identity keys

The lattice terms stand `U (cap + 1)` times, a loss of 52.2 bits at the first row and 48.1 at the last for `2^40` Offers, where
`Nilas.AtRows` loses 40. The small terms below say nothing of that sum, and leave out two prices that each lattice term
carries. The step from SelfTargetMSIS with two calls of `H` to its published form, `(n + 2)² / 2^384` for a solver with `n` calls, sums
to `2^-75.8` at the first three rows and `2^-79.9` at the last at the caps below, and for queries in superposition
the sum passes 1 near `2^103` to `2^107` queries (one term alone is void from `2^127`).
Finite precision is not counted for these reductions; at `2^-199` a term, as in `Cost.oneSignerRows`, it would sum to `2^-146.8`. The hashes are random oracles, draws are ideal, and the
prices and limits that `Nilas.Statement.Rows` states hold here too. -/
noncomputable section
namespace Nilas.Count
open Common ShortLived
/-- MLWE and SelfTargetMSIS, once for each Offer and each guess of the session that was left. -/
def lattice (w : Row) (T L n U : ℕ) (𝒜 : Leak.Adversary (rowParams w T) (stock L)) : ℝ :=
  ∑ u ∈ Finset.range U, ∑ i ∈ Finset.range (w.cap + 1),
    (max 0 (World.rom.mlwe65 (Answered.toKey w.widths (Answered.skip i (Leak.toCore _ _ n U u 𝒜)))) +
      World.rom.stmsis65 (toSis w.widths (Answered.skip i (Leak.toCore _ _ n U u 𝒜))))
/-- **Against classical adversaries**, for at most `2^128` calls of the oracles in all and `2^40` Offers: the figures of
`Nilas.Leak.AtRows`, with the lattice terms summed over the guesses too. Here `m` is the most signatures in an output. -/
def AtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m : ℕ) (𝒜 : Leak.Adversary (rowParams w T) (stock L)),
  Leak.Moves _ _ 𝒜 qS U m → (∀ i, (𝒜 i).Calls Leak.Call.isOracle q) →
  calls (rowParams w T) n (q + Leak.extra (rowParams w T) qS (2 * L + 4)) (2 * qS + n) m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  chance _ _ n 𝒜 ≤ Leak.outside _ _ n m 𝒜 + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203
end Nilas.Count
