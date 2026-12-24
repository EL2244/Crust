import Nilas.Statement.Rows
import Common.Hops.Gains
/-! # Nilas against quantum adversaries: one bound on all advantages

`AtRowsQuantum` sums advantages. To read it as a number, each advantage takes the bound that is assumed for all solvers of its size. For
EUF-CMA and SelfTargetMSIS no such bound lies under the chance of a search among the challenges, about `d q / #Ball` for `q` calls in `d` layers. -/
noncomputable section
namespace Nilas
open Common ShortLived Finset

/-- **The bound with one price.** For at most `2^128` calls in all, if each advantage is at most `δ`, for a `δ` of at least `2^-95`, the chance is at
most `(2.02 U + n + 2) δ`. -/
def Priced : Prop := ∀ w ∈ rows, ∀ (T L n q d h qS U m N : ℕ) (δ : ℝ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move (rowParams w T) (stock L)) Move.Reply (Output (stock L))),
  𝒜.Caps Move.isOracle 1 q d h → Moves _ _ 𝒜.shadow qS U m → q + h + own (rowParams w T) n qS m (2 * L + 4) ≤ N → d ≤ q → U ≤ N →
  N ≤ 2 ^ 128 → 1 / 2 ^ 95 ≤ δ → (∀ p, World.rom.euf65 false L (toEuf _ _ n p 𝒜.shadow) ≤ δ) → World.rom.msis65 (toMsis _ _ n 𝒜.shadow) ≤ δ →
  (∀ u, World.rom.mlwe65 (toKey w.widths (toCore _ _ n U u 𝒜.shadow)) ≤ δ ∧ World.rom.stmsis65 (toSis w.widths (toCore _ _ n U u 𝒜.shadow)) ≤ δ) →
  chance _ _ n 𝒜.shadow ≤ (2.02 * U + n + 2) * δ

/-- **Where the search leaves room.** The solvers of `Nilas.Solvers` answer a call by two calls at most. For `d q ≤ 2^160`, as at `2^96` calls in `2^64` layers,
and `2^128` further classical calls, the rule on searches prices a search among the challenges by such a solver at `2^-62` at most. At this `δ`, `2^40` Offers and `2^10`
identity keys the number of `Priced` is under `2^-20`. In the usual model of queries a slot costs four calls in four layers, and the two figures are about `2^-59` and `2^-18` (computed).
The same `δ` bounds MLWE and MSIS. The linear rule of security/margins.md gives `2^-62` for solvers of work up to `2^114` in the model Core, or `2^97.8` at its prices
for a quantum sieve. This covers `2^96` calls in all. At `2^128` classical calls the rule puts the `2^40` terms of MLWE near `2^-13` (estimated).
**Where it leaves none.** Grover's search with four calls in four layers for a round succeeds with chance about `d q / (4 #Ball)`, which is an estimate outside
Lean. At `2^128` calls in `2^64` layers this lies between `2^-36` and `2^-35`, and `2^40` times it passes 16. At full depth `2^40` times it passes 1 at `2^94` calls,
where `d q / #Ball` gives `2^92.7` and the rule's price `4 d q / #Ball` gives `2^91.7`. -/
def Searched : Prop :=
  (∀ q d h n : ℕ, d * q ≤ 2 ^ 160 → h ≤ 2 ^ 128 → n ≤ 2 ^ 128 → (Gains.quantum q d h).search 2 n (1 / #Ball) ≤ 1 / 2 ^ 62) ∧
  (2.02 * 2 ^ 40 + 2 ^ 10 + 2) * (1 / 2 ^ 62 : ℝ) < 1 / 2 ^ 20 ∧
  let grover (q d : ℕ) : ℝ := d * q / (4 * #Ball)
  1 / 2 ^ 36 < grover (2 ^ 128) (2 ^ 64) ∧ grover (2 ^ 128) (2 ^ 64) < 1 / 2 ^ 35 ∧ 16 < 2 ^ 40 * grover (2 ^ 128) (2 ^ 64) ∧
    1 < 2 ^ 40 * grover (2 ^ 94) (2 ^ 94)
end Nilas
