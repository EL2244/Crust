import Pingo.Coin.Statement.Coin
import Pingo.Coin.Statement.Masks

/-! # Pingo: the window and the lack (Lemma 9 (c) and (d))

For one attempt let `n_H` sum the scores of the honest active signers `H`, and put `v_H = n_H + E`, as an integer. The
cheaters' scores sum to an integer `n_C` between their extreme totals `m⁻` and `m⁺`, written `bottom` and `top`. The attempt can
be released only if `v ≡ E + n_H + n_C` lies in the window `[v₀, v₁)` modulo `2¹³`.

* `Window` is part (c): if the totals are at most 7.3 nats in size, a value in the window has `K < n_E`, is the integer
  `E + n_H + n_C` itself, and puts `v_H` in `𝒲 = [v₀ - m⁺, v₁ - m⁻)`. `WindowOfRow` is the same for every row that meets its formulas
  and ranges, and `Room` holds the figures of the proof in proofs/pingo.md.
* `Lack` is part (d). The response of a released attempt is free of the key where the coin has the mass of `E_∞`. The true
  coin holds only the terms `0 ≤ K < n_E`. On `𝒲` the *lack* makes up for the others, and its mass is at most
  `(1 + ε)(δ⁺(m⁺) + δ⁻(m⁻))`. `LackFinite` shows that this bound is finite where `e^(δ n_H)` has a finite mean.

**Model.** The honest total `n_H` has any distribution `p` on the integers, independent of the coin, where that file takes a
sum of `h` draws from the distribution `π₁` of one score. Masses lie in `[0, ∞]`, so no sum has to converge. Part (d) holds for
all values of `n_E`, `far`, `v₀` and `v₁`. The extreme totals are any integers. Where that file puts `m^± = ∓∞`, no `n_C` exists,
`𝒲` is empty and the lack is zero, so nothing is claimed. `Window` has four premises: `d` is the true value for the masks that
the scores read (Theorem C), each honest score stands unchanged in the list (Lemma 6 (c)), the cheaters' shown scores and
masks sum to such an `n_C` (Lemmas 2 (a) and 8 (a)), and the totals stay within 7.3 nats (an abort of the game).

**Not claimed here.** The bound on the lack is a formula and no figure. For one value of `m⁺` it can pass 1. It is small only as
a mean over the shifts and rotations of the cheaters and over `π₁`. This mean gives the number `Z` of the theorem
(`Scores.rowZ`), whose size `Bound.RowLack` bounds. The bound of 7.3 nats can fail, since extreme totals reach 9.9 nats on one
row, and the size of this chance (`Scores.tailMean`) is bounded by `Bound.RowTail`. `Pingo.Witness.window_rate` bounds the chance that an honest
attempt with exact draws misses the window. Parts (b) and (e) of the lemma are in `Scores.Statement.Attempt`. -/
noncomputable section
namespace Pingo.Coin
open Common Finset Classical
open scoped ENNReal

/-- Part (c) for the row `r`. The active signers are `A`, their masks `ρ` and their shown scores `o`. -/
def Row.Window (r : Row) : Prop := ∀ (ι : Type) [DecidableEq ι] (A H : Finset ι) (b : CoinBits r.nE) (ρ o : ι → Score)
  (n : ι → ℤ) (nC top bottom : ℤ), H ⊆ A → (∀ i ∈ H, o i = shown (n i) (ρ i)) → ∑ j ∈ A \ H, (o j + ρ j) = (nC : Score) →
  bottom ≤ nC → nC ≤ top →
  (|∑ i ∈ H, n i + top| : ℤ) * delta ≤ 7.3 → (|∑ i ∈ H, n i + bottom| : ℤ) * delta ≤ 7.3 →
  r.InWindow (total (masked (r.coin b) A ρ) A o) →
  ones b.2 < r.nE ∧ ((total (masked (r.coin b) A ρ) A o).val : ℤ) = r.coin b + ∑ i ∈ H, n i + nC ∧
  r.v0 - top ≤ ∑ i ∈ H, n i + r.coin b ∧ ∑ i ∈ H, n i + r.coin b < r.v1 - bottom

/-- **Lemma 9 (c)**, on all rows. -/
def Window : Prop := ∀ r ∈ rows, r.Window

/-- **Part (c) for every row** whose derived numbers are the values of their formulas and that lies in the ranges. -/
def WindowOfRow : Prop := ∀ r : Row, r.Values → r.Sizes → r.Window

/-- **The room around the window.** The modulus is 22.18 nats, and on each row the values `far` to `far + 255` of the last case
lie 7.39 nats or more from the window, on both sides. -/
def Room : Prop := (22.18 ≤ 2 ^ 13 * delta ∧ 2 ^ 13 * delta < 22.19) ∧
  ∀ r ∈ rows, 7.39 ≤ ((r.far : ℝ) - (r.v1 - 1)) * delta ∧ 7.39 ≤ ((r.v0 : ℝ) + 2 ^ 13 - (r.far + 255)) * delta

/-- `Υ`, the distribution of `v_H`: the coin plus an independent honest total. -/
def Row.upsilon (r : Row) (p : PMF ℤ) : PMF ℤ := conv r.coinLaw p

/-- The part of `Υ_∞` from the integers `K` in `I`. -/
def upsilonPart (I : Set ℤ) (p : PMF ℤ) (v : ℤ) : ℝ≥0∞ := mean p fun n => coinPart I (v - n)

/-- `Υ_∞`, the same sum with `E_∞` for the coin. -/
def upsilonInf (p : PMF ℤ) (v : ℤ) : ℝ≥0∞ := mean p fun n => coinInf (v - n)

/-- The lack: `Υ₁`, from `K < 0`, on `[v₀ - m⁺, ∞)`, plus `Υ₂`, from `K ≥ n_E`, below `v₁ - m⁻`. -/
def Row.lack (r : Row) (p : PMF ℤ) (top bottom : ℤ) (v : ℤ) : ℝ≥0∞ :=
  (if r.v0 - top ≤ v then upsilonPart (Set.Iio 0) p v else 0) +
    if v < r.v1 - bottom then upsilonPart (Set.Ici (r.nE : ℤ)) p v else 0

/-- `δ⁺(m) = E (ρ₀^(v₀ - m - n_H) - 1)₊`. The map `ENNReal.ofReal` takes the positive part. -/
def Row.deltaPlus (r : Row) (p : PMF ℤ) (m : ℤ) : ℝ≥0∞ := mean p fun n => ENNReal.ofReal (rho ^ (r.v0 - m - n) - 1)

/-- `δ⁻(m) = E (2^(-n_E) - ρ₀^(v₁ - m - n_H))₊`. -/
def Row.deltaMinus (r : Row) (p : PMF ℤ) (m : ℤ) : ℝ≥0∞ :=
  mean p fun n => ENNReal.ofReal (2⁻¹ ^ r.nE - rho ^ (r.v1 - m - n))

/-- **Lemma 9 (d).** On `𝒲`, `Υ_∞ ≤ Υ + lack`. The lack has mass at most `(1 + ε)(δ⁺(m⁺) + δ⁻(m⁻))`, and at least `1 - ε` times
this sum. The function `δ⁺` is nondecreasing, and `δ⁻` is nonincreasing. -/
def Lack : Prop := ∀ (r : Row) (p : PMF ℤ),
  (∀ top bottom : ℤ,
    (∀ v, r.v0 - top ≤ v → v < r.v1 - bottom → upsilonInf p v ≤ r.upsilon p v + r.lack p top bottom v) ∧
    ∑' v, r.lack p top bottom v ≤ ENNReal.ofReal (1 + eps) * (r.deltaPlus p top + r.deltaMinus p bottom) ∧
    ENNReal.ofReal (1 - eps) * (r.deltaPlus p top + r.deltaMinus p bottom) ≤ ∑' v, r.lack p top bottom v) ∧
  Monotone (r.deltaPlus p) ∧ Antitone (r.deltaMinus p)

/-- **The two terms are finite.** `δ⁺(m) ≤ ρ₀^(v₀ - m) E e^(δ n_H)`, where the mean is 1 for honest scores by Lemma 7 of proofs/pingo.md, and `δ⁻(m) ≤ 2^(-n_E)`. -/
def LackFinite : Prop := ∀ (r : Row) (p : PMF ℤ) (m : ℤ),
  r.deltaPlus p m ≤ ENNReal.ofReal (rho ^ (r.v0 - m)) * mean p (fun n => ENNReal.ofReal (Real.exp (delta * n))) ∧
  r.deltaMinus p m ≤ 2⁻¹ ^ r.nE

end Pingo.Coin
