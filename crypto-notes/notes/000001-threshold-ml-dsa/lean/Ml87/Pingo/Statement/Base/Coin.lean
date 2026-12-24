import Pingo.Coin.Statement.Rows
import Ml87.Common.Dist
-- A copy of parts of `Pingo.Coin.Statement.Coin`, `Masks` and `Lack`, with no constant changed.
/-! # The coin of an attempt, the window and the lack -/
noncomputable section
namespace Pingo.Coin
open Common Finset Classical
open scoped ENNReal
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

/-! ## The window and the lack -/
/-- Scores as they travel: integers modulo `2¹³`. -/
abbrev Score := ZMod (2 ^ 13)
section Values
variable {ι : Type}
/-- `d`, the coin under the masks of the active signers `A`. -/
def masked (E : ℤ) (A : Finset ι) (ρ : ι → Score) : Score := E + ∑ i ∈ A, ρ i
/-- `o_i`, the score `n` as its signer shows it. -/
def shown (n : ℤ) (ρ : Score) : Score := n - ρ
/-- `v`, the value that the test of the window reads. -/
def total (d : Score) (A : Finset ι) (o : ι → Score) : Score := d + ∑ j ∈ A, o j
/-- The test of the window `[v₀, v₁)`. -/
def Row.InWindow (r : Row) (v : Score) : Prop := r.v0 ≤ v.val ∧ v.val < r.v1
end Values
/-- Part (c) for the row `r`. The active signers are `A`, their masks `ρ` and their shown scores `o`. -/
def Row.Window (r : Row) : Prop := ∀ (ι : Type) [DecidableEq ι] (A H : Finset ι) (b : CoinBits r.nE) (ρ o : ι → Score)
  (n : ι → ℤ) (nC top bottom : ℤ), H ⊆ A → (∀ i ∈ H, o i = shown (n i) (ρ i)) → ∑ j ∈ A \ H, (o j + ρ j) = (nC : Score) →
  bottom ≤ nC → nC ≤ top →
  (|∑ i ∈ H, n i + top| : ℤ) * delta ≤ 7.3 → (|∑ i ∈ H, n i + bottom| : ℤ) * delta ≤ 7.3 →
  r.InWindow (total (masked (r.coin b) A ρ) A o) →
  ones b.2 < r.nE ∧ ((total (masked (r.coin b) A ρ) A o).val : ℤ) = r.coin b + ∑ i ∈ H, n i + nC ∧
  r.v0 - top ≤ ∑ i ∈ H, n i + r.coin b ∧ ∑ i ∈ H, n i + r.coin b < r.v1 - bottom
/-- `Υ`, the distribution of `v_H`: the coin plus an independent honest total. -/
def Row.upsilon (r : Row) (p : PMF ℤ) : PMF ℤ := conv r.coinLaw p
/-- `Υ_∞`, the same sum with `E_∞` for the coin. -/
def upsilonInf (p : PMF ℤ) (v : ℤ) : ℝ≥0∞ := mean p fun n => coinInf (v - n)
/-- The part of `Υ_∞` from the integers `K` in `I`. -/
def upsilonPart (I : Set ℤ) (p : PMF ℤ) (v : ℤ) : ℝ≥0∞ := mean p fun n => coinPart I (v - n)
/-- The lack: `Υ₁`, from `K < 0`, on `[v₀ - m⁺, ∞)`, plus `Υ₂`, from `K ≥ n_E`, below `v₁ - m⁻`. -/
def Row.lack (r : Row) (p : PMF ℤ) (top bottom : ℤ) (v : ℤ) : ℝ≥0∞ :=
  (if r.v0 - top ≤ v then upsilonPart (Set.Iio 0) p v else 0) +
    if v < r.v1 - bottom then upsilonPart (Set.Ici (r.nE : ℤ)) p v else 0
/-- `δ⁺(m) = E (ρ₀^(v₀ - m - n_H) - 1)₊`. The map `ENNReal.ofReal` takes the positive part. -/
def Row.deltaPlus (r : Row) (p : PMF ℤ) (m : ℤ) : ℝ≥0∞ := mean p fun n => ENNReal.ofReal (rho ^ (r.v0 - m - n) - 1)
/-- `δ⁻(m) = E (2^(-n_E) - ρ₀^(v₁ - m - n_H))₊`. -/
def Row.deltaMinus (r : Row) (p : PMF ℤ) (m : ℤ) : ℝ≥0∞ :=
  mean p fun n => ENNReal.ofReal (2⁻¹ ^ r.nE - rho ^ (r.v1 - m - n))
end Pingo.Coin
