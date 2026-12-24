import Moulin.Statement.OneBlock
import Moulin.Statement.Locks
/-! # How often a lock opens in an honest run: the definitions

This is the three-round form of unaided Moulin, in an honest run: the nonce bits, the coins of the noise `E` and the mask `r` are
uniform, all replies are true, and the challenge is fixed apart from the nonce. A lock then opens just when the cell of `r` is one that
`Moulin.Select` gives to it (`Moulin.Locks`). One false reply keeps both locks shut, but for `P^-3`.

The file holds definitions and no claim. `publicMean` is the mean over the opened value `v`, whose computed values are 0.5855 and 0.5293. At single values of `v` the
public probability falls lower, to a computed 0.571 and 0.508. Witness/SplitRate bounds the mean from above by that of four rounds, and no claim bounds it from
below. The rows' dithers do not enter.

The rate is not the chance of a signature. An attempt also misses if it is void, if no offset gives a challenge, if its
response is too long or if it needs more than 55 hints. No claim bounds `run` or `both`, so no count of attempts follows. No theorem joins this rate to the protocol as a game. -/
noncomputable section
namespace Moulin.SplitRate
open Common Finset Classical

/-- The mean over a uniform `v` of the public probability that one of the two locks opens, as in `Verdict.Split.test`. -/
def publicMean (ρ : Row) : ℝ := (∑ v : Fp, ∑ d : Fin 2,
  density * ∑ y : Fp with Select.Opens ρ v d ((v - y).val / 2 ^ 37), Real.exp (-(y.val : ℝ) / (6 * variance))) / P
/-- Attempt `j` of the block `β` opens a lock on the true `v`, under the key `s` and the challenge `c`. -/
def Opens (ρ : Row) (s : Pair) (c : Challenge) (j : Fin 4) (β : Block) (u : Coin) (r : Fp) : Prop :=
  Locks.outcome ρ ((linearForm c.1 (cross ρ (β.nonce j) s) (gram ρ s) + u.E) + r) (r.val / 2 ^ 37) ≠ none
def run (ρ : Row) (s : Pair) (c : Challenge) (j : Fin 4) : PMF Prop :=
  (unif Block).bind fun β => (unif Coin).bind fun u => (unif Fp).bind fun r => .pure (Opens ρ s c j β u r)
/-- Two attempts of one block, each with its own noise and mask. -/
def both (ρ : Row) (s : Pair) (c c' : Challenge) (j j' : Fin 4) : PMF Prop :=
  (unif Block).bind fun β => (unif Coin).bind fun u => (unif Fp).bind fun r => (unif Coin).bind fun u' => (unif Fp).bind fun r' =>
    .pure (Opens ρ s c j β u r ∧ Opens ρ s c' j' β u' r')

end Moulin.SplitRate
