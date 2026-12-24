import Pingo.Coin.Statement.Rows
import Common.Dist

/-! # Pingo: the coin of an attempt

Each attempt has a secret integer `E` whose masses are nearly geometric, `(1 - ρ₀) ρ₀^E` with `ρ₀ = 2^(-1/256)`. It is
`256 K + 16 J₁ + J₀`, a function of `94 + n_E` fair bits.

* `K` counts the leading ones among `n_E` bits (the *chain*). If all are ones, `256 K` gives way to the number `far` of the row.
* Each digit `J₀`, `J₁` comes from an alias table (Walker, 1977). Four bits name a cell, and 43 more keep the cell or take
  its alias. The cell is kept if its threshold, read from the highest bit, has a one at the place of the first zero among
  the 43 bits.
* `E_∞` continues the two tables to all integers `K`, with the mass `2^-(K+1)` on `K`. It is not a probability, since its
  masses grow as `K` falls.

The claims are exact laws of the rule of the first zero, the chain, a digit and the coin (`FirstZero`, `Chain`, `DigitMass`,
`CoinMass`), that the two printed tables hold the rounded masses (`Rounded`), and the bound `ε = 2^-42.7` on the relative
distance from the geometric masses (`Ripple`).

**Model.** The bits are fair and independent, as the ideal functionality for the coins draws them. That the circuit on
shared bits computes `coin` is a claim on the engine, and no part of this file. Nothing here is a premise. -/
noncomputable section
namespace Pingo.Coin
open Common Finset Classical
open scoped ENNReal

/-! ## The coin as a function of fair bits -/

/-- The number of leading ones in a list of bits. It is also the place of the first zero, counted from 0, if there is one. -/
def ones : {n : ℕ} → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, r => if r 0 then ones (Fin.tail r) + 1 else 0

/-- The rule of the first zero: the bit of the threshold, written in `n` bits and read from the highest, at the place of the
first zero among the `n` bits `r`, and 0 if there is no zero. -/
def keeps {n : ℕ} (th : ℕ) (r : Fin n → Bool) : Bool := decide (ones r < n) && th.testBit (n - 1 - ones r)

/-- The cell that four bits name, lowest bit first. -/
def cell (c : Fin 4 → Bool) : Fin 16 := Fin.ofNat 16 ((c 0).toNat + 2 * (c 1).toNat + 4 * (c 2).toNat + 8 * (c 3).toNat)

/-- An alias table: a threshold and an alias for each of sixteen cells. -/
structure Table where
  th : Fin 16 → ℕ
  al : Fin 16 → Fin 16

/-- The fair bits of one digit: four for the cell and 43 for the threshold. -/
abbrev DigitBits := (Fin 4 → Bool) × (Fin 43 → Bool)

/-- The digit: the cell if the rule of the first zero keeps it, and its alias otherwise. -/
def Table.digit (t : Table) (b : DigitBits) : Fin 16 := if keeps (t.th (cell b.1)) b.2 then cell b.1 else t.al (cell b.1)

/-- The mass of the digit `J` in units of `2⁻⁴⁷`: its own threshold, and what each cell with the alias `J` does not keep. -/
def Table.mass (t : Table) (J : Fin 16) : ℕ := t.th J + ∑ c with t.al c = J, (2 ^ 43 - t.th c)

/-- The table of the low digit `J₀`. -/
def low : Table where
  th := ![0x00000000000, 0x7ef835ec3be, 0x7f7bf2b9d30, 0x7f79c9487a2, 0x7deaacc23d5, 0x7ef3680ed27, 0x7e176aa4b86,
    0x7d949fd56ad, 0x7fd11ea9f76, 0x7f78a4ca10b, 0x7f206828a04, 0x7ec8689b412, 0x7e70a5f7abf, 0x7e192013b69, 0x7dc1d6c5540,
    0x7d6ac9e2946]
  al := ![0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 1, 1, 2, 4, 7]

/-- The table of the high digit `J₁`. -/
def high : Table where
  th := ![0x00000000000, 0x715bc41bc49, 0x77fa7278e57, 0x75dad9c1b42, 0x7eaccfea908, 0x6ca5c48f1ef, 0x60cfa452771,
    0x5ae73d32a76, 0x7acb449b73d, 0x75968409150, 0x709a4491fb0, 0x6bd420f03e8, 0x6741cdde2a7, 0x62e118fc086, 0x5eafe7c1e43,
    0x5aac367cc48]
  al := ![0, 0, 1, 2, 3, 4, 5, 6, 0, 0, 0, 1, 1, 2, 3, 7]

/-- `16 J₁ + J₀`, with `J₀` from the table `t₀` and the first bits, and `J₁` from `t₁` and the second. -/
def digits (t₀ t₁ : Table) (b : DigitBits × DigitBits) : ℕ := 16 * (t₁.digit b.2).val + (t₀.digit b.1).val

/-- The fair bits of a coin: those of the two digits, and the `n` bits of the chain. -/
abbrev CoinBits (n : ℕ) := (DigitBits × DigitBits) × (Fin n → Bool)

/-- The coin `E = 256 K + 16 J₁ + J₀`, with `far` in the place of `256 K` if the chain has no zero. -/
def coin (n far : ℕ) (b : CoinBits n) : ℕ := (if ones b.2 < n then 256 * ones b.2 else far) + digits low high b.1

/-! ## Distributions -/

/-- The distribution of `16 J₁ + J₀`. -/
def digitsLaw (t₀ t₁ : Table) : PMF ℤ := (unif (DigitBits × DigitBits)).map fun b => (digits t₀ t₁ b : ℤ)

/-- The distribution of the coin. -/
def coinLaw (n far : ℕ) : PMF ℤ := (unif (CoinBits n)).map fun b => (coin n far b : ℤ)

/-- The joint distribution of the coin and the flag that says whether `K < n`. -/
def flagged (n far : ℕ) : PMF (ℤ × Bool) := (unif (CoinBits n)).map fun b => ((coin n far b : ℤ), decide (ones b.2 < n))

/-- The coin of a row. -/
def Row.coin (r : Row) (b : CoinBits r.nE) : ℕ := Coin.coin r.nE r.far b

/-- The distribution of the coin of a row. -/
def Row.coinLaw (r : Row) : PMF ℤ := Coin.coinLaw r.nE r.far

/-- The joint distribution of the coin of a row and its flag. -/
def Row.flagged (r : Row) : PMF (ℤ × Bool) := Coin.flagged r.nE r.far

/-- Two tables continued to the integers `K` in the set `I`: the mass at `e` of `256 K + 16 J₁ + J₀`, where `K` has the mass
`2^-(K+1)`. -/
def continued (t₀ t₁ : Table) (I : Set ℤ) (e : ℤ) : ℝ≥0∞ :=
  ∑' K : ℤ, if K ∈ I then (2 : ℝ≥0∞) ^ (-(K + 1)) * digitsLaw t₀ t₁ (e - 256 * K) else 0

/-- The part of `E_∞` from the integers `K` in `I`. -/
def coinPart (I : Set ℤ) : ℤ → ℝ≥0∞ := continued low high I

/-- `E_∞`. -/
def coinInf : ℤ → ℝ≥0∞ := coinPart Set.univ

/-- `ρ₀ = 2^(-1/256)`, which is `e^(-δ)`. -/
def rho : ℝ := 2 ^ (-(1 / 256 : ℝ))

/-- `ε = 2^-42.7`. -/
def eps : ℝ := 2 ^ (-(42.7 : ℝ))

/-- The geometric mass `(1 - ρ₀) ρ₀^e`, at every integer `e`. -/
def geometric (e : ℤ) : ℝ := (1 - rho) * rho ^ e

/-- The mass `x` lies within `1 ± ε` of `y`. -/
def Within (x : ℝ≥0∞) (y : ℝ) : Prop := ENNReal.ofReal ((1 - eps) * y) ≤ x ∧ x ≤ ENNReal.ofReal ((1 + eps) * y)

/-- Two tables, continued to all integers, lie within `1 ± ε` of the geometric masses. -/
def Near (t₀ t₁ : Table) : Prop := ∀ e : ℤ, Within (continued t₀ t₁ Set.univ e) (geometric e)

/-! ## Claims -/

/-- **The rule of the first zero keeps with the chance of the threshold**, for `n` bits and each threshold below `2^n`. The
tables take `n = 43`. -/
def FirstZero : Prop := ∀ n th : ℕ, th < 2 ^ n → (unif (Fin n → Bool)).map (keeps th) true = th / 2 ^ n

/-- **The chain.** The count `ones` is `K` exactly if the first `K` bits are ones and the next bit, if there is one, is a
zero. It has the mass `2^-(K+1)` at `K < n` and `2^-n` at `n`. -/
def Chain : Prop := ∀ n K : ℕ,
  (∀ r : Fin n → Bool, ones r = K ↔ K ≤ n ∧ (∀ i : Fin n, i.val < K → r i = true) ∧ ∀ i : Fin n, i.val = K → r i = false) ∧
  (unif (Fin n → Bool)).map ones K = if K < n then 2⁻¹ ^ (K + 1) else if K = n then 2⁻¹ ^ n else 0

/-- **The mass of a digit**, for each table with thresholds of 43 bits. -/
def DigitMass : Prop := ∀ t : Table, (∀ c, t.th c < 2 ^ 43) → ∀ J, (unif DigitBits).map t.digit J = t.mass J / 2 ^ 47

/-- The table has thresholds of 43 bits, and holds masses in proportion to `x^J`, rounded to nearest at `2⁻⁴⁷`, where the
digit 0 takes the remainder of `2⁴⁷`. -/
def Table.Rounds (t : Table) (x : ℝ) : Prop :=
  (∀ c, t.th c < 2 ^ 43) ∧ ∑ J, t.mass J = 2 ^ 47 ∧
  ∀ J : Fin 16, J ≠ 0 → (t.mass J : ℤ) = round (2 ^ 47 * x ^ J.val / ∑ j : Fin 16, x ^ j.val)

/-- **The printed tables hold the rounded masses**, in proportion to `ρ₀^j` and `ρ₀^(16 j)`. -/
def Rounded : Prop := low.Rounds rho ∧ high.Rounds (rho ^ 16)

/-- **The masses of `E_∞` and of the coin.**
1. At `e = 256 K + 16 J₁ + J₀` only this `K` has mass, and the mass is `2^-(K+1)` times those of the two digits.
2. With `K < n` the coin has the mass of `E_∞` on `[0, 256 n)`, and none elsewhere.
3. The whole coin adds the last case, with the chance `2^-n`, from `far` on.
4. If `far` is `256 n` or more, then `K < n` exactly if the coin is below `256 n`. -/
def CoinMass : Prop :=
  (∀ (I : Set ℤ) (K : ℤ) (J₀ J₁ : Fin 16), coinPart I (256 * K + 16 * J₁.val + J₀.val) =
    if K ∈ I then (2 : ℝ≥0∞) ^ (-(K + 1)) * (high.mass J₁ / 2 ^ 47 * (low.mass J₀ / 2 ^ 47)) else 0) ∧
  ∀ n far : ℕ,
    (∀ e : ℤ, flagged n far (e, true) = if 0 ≤ e ∧ e < 256 * n then coinInf e else 0) ∧
    (∀ e : ℤ, coinLaw n far e =
      (if 0 ≤ e ∧ e < 256 * n then coinInf e else 0) + 2⁻¹ ^ n * digitsLaw low high (e - far)) ∧
    (256 * n ≤ far → ∀ b : CoinBits n, ones b.2 < n ↔ coin n far b < 256 * n)

/-- **The masses are geometric within `1 ± ε`**: those of `E_∞` at each integer, and on each row those of the coin below
`256 n_E`. -/
def Ripple : Prop :=
  Near low high ∧ ∀ r ∈ rows, ∀ e : ℤ, 0 ≤ e → e < 256 * r.nE → Within (r.coinLaw e) (geometric e)

end Pingo.Coin
