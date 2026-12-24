import Ml87.Nilas.Statement.BoundU
import Ml87.Nilas.Statement.Rows
import Ml87.ShortLived.Statement.ManyRows
-- A copy of `Nilas.Statement.RowsU` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Theorem B of proofs/nilas.md at the rows of specs/nilas.md, with ML-DSA-87 identity keys

The figures do not reach category 5, and MLWE-G at these widths has an estimate and no proof (`Ml87.Main`). -/
noncomputable section
namespace Nilas.U
open Common ShortLived Classical Finset
variable (w : Row) (T L n R U : ℕ) (𝒜 : Adversary (rowParams w T) (stock L))
/-- MLWE-G at the widths (6.1, 3.3) once for each Offer, and SelfTargetMSIS-87 once for each identity key and rank up to `R`. -/
def lattice : ℝ :=
  ∑ u ∈ range U, max 0 (Many.mlweG Many.sigma0 (Many.toKeyT w.widths Many.sigma0 U u (toCoreU _ _ U n none u 𝒜))) +
    ∑ g ∈ (groups n).filter (·.2 ≤ R), World.rom.stmsis87 (Many.toSisMany w.widths U (toCoreU _ _ U n (some g) 0 𝒜).out)
/-- **Against classical adversaries**, for at most `2^128` calls of the oracles in all and `2^40` Offers. The term
`R n / 2^149` is that of planting, `2^-190` for each Offer and group of rank up to `R`; the last is for collisions in all groups. -/
def AtRows : Prop := ∀ w ∈ rows, ∀ (T L n R q qS U m : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Counted _ _ 𝒜 q qS U m → Ranked R 𝒜 → calls (rowParams w T) n q qS m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  chance _ _ n 𝒜 ≤ outer w T L n 𝒜 m + (1 + 1 / 2 ^ 23) * lattice w T L n R U 𝒜 + 1 / 2 ^ 203 + R * n / 2 ^ 149 + n / 2 ^ 240
/-- **Against quantum adversaries** with `q` calls in superposition, in `d` layers, and `h` classical calls, where `C` bounds
the classical calls of the oracles in one run, the layers' own included, and `N` all calls. At `U = 2^40`, `d = 2^64`,
`C = 2^80`, `N = 2^128`, `n = 2^10` and `R = 1` the last four terms come to about `2^-121`, `2^-127`, `2^-139` and `2^-150`. The
second and the last grow with the depth, to about `2^-63` and `2^-102` as `d` nears `N`. These terms pass 1 from `N = 2^169`
on, from `2^160` on at full depth and `U = 2^40`, and from `2^162` on at `n = 2^10` if `d + C` nears `N`. By estimate, a search among challenges puts the terms for SelfTargetMSIS near `R n d N / 2^257`, which is `2^-55` at the counts above, and those for identity keys near `n d N / 2^257`. The game and the reductions run the
adversary's classical shadow, and `Nilas.Solvers` with `Nilas.U.Solvers` says that each reduction is then a quantum program;
the count of calls that `Nilas.U.Solvers` certifies is another and looser one, about `2^105.5` at `U = 2^40` Offers with `3963` sessions each. -/
def AtRowsQuantum : Prop := ∀ w ∈ rows, ∀ (T L n R q d h qS U m C N : ℕ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Move (rowParams w T) (stock L)) Move.Reply (Output (stock L))),
  𝒜.Caps Move.isOracle 1 q d h → Moves _ _ 𝒜.shadow qS U m → Ranked R 𝒜.shadow →
  h + own (rowParams w T) n qS m (2 * L + 4) + 30000 * (U + 1) ≤ C → q + C ≤ N → d ≤ q → U ≤ 2 ^ 40 → N ≤ 2 ^ 256 →
  chance _ _ n 𝒜.shadow ≤ outer w T L n 𝒜.shadow m + 1.002 * lattice w T L n R U 𝒜.shadow +
    N ^ 3 / 2 ^ 505 + U * (d + 1) * N / 2 ^ 359 + R * n / 2 ^ 149 + n * ((d + C) * N ^ 2) / 2 ^ 496
end Nilas.U
