import Glaze.Counted.Statement.Rows
/-! # Glaze with a count for each signer set: the rows

Table 2 of proofs/glaze-set-counts.md, the deviations and `B` of Table 3, and figures that follow from them by arithmetic. The weights, (1′) and the first term of (2′) are those of
`Counted/Statement/Rows`. No key is drawn here. The level, the chain, `Z`, tails, `η₂`, the loss in bits, the chance that a key fails and all prices are outside. -/
noncomputable section
namespace SetCounts
open Finset
open Glaze.Game.Joined

/-- A row: its number, the format, the class, the printed variance of a rest in thousandths and the printed terms of (2′) in units of `10⁻⁴`, the three total deviations (the last is zero on a plain row), and `10⁴ B`. -/
structure Entry where (number format : ℕ) (key : Counted.Class) (rest : ℕ) (terms : ℕ × ℕ) (dev : ℕ × ℕ × ℕ) (bt : ℕ)
/-- One list of `α_z` serves both parts, `n_P = 1`, and a pool has at most `2¹⁴` attempts. -/
def row (number format T N h : ℕ) (early : Bool) (α : List ℚ) (a many : List ℤ) (U rest : ℕ) (terms : ℕ × ℕ) (dev : ℕ × ℕ × ℕ) (bt : ℕ) : Entry :=
  ⟨number, format, ⟨T, N, h, α, α, a, many, early, 1, 2 ^ 14, U⟩, rest, terms, dev, bt⟩
def table : List Entry := [
  row 1 65 17 25 2 false [89.64, 75.65, 2421] [244, 57, 5] [123608] 12500 872 (6804, 3170) (125000, 26000, 50000) 1020,
  row 2 65 17 25 3 false [59.26, 94.86, 297.2] [270, 39, 13] [87258, 8228, 9056] 14300 808 (8140, 1829) (125000, 26000, 50000) 981,
  row 3 65 17 25 2 true [45.85, 152.2, 718.7] [280, 30, 18] [67000] 25600 1147 (7835, 2135) (115000, 25000, 50000) 1249,
  row 4 65 17 25 3 true [50.49, 173.5, 204.8] [290, 23, 21] [52452, 13199, 14526] 31600 977 (7959, 2010) (115000, 25000, 50000) 1154,
  row 5 87 17 25 2 false [56.84, 105, 1035] [265, 42, 12] [92032] 68500 1005 (7447, 2522) (100000, 22000, 50000) 589,
  row 6 87 17 25 3 false [51.9, 128.3, 222.4] [282, 29, 18] [67684, 11023, 12132] 80200 878 (8318, 1651) (100000, 22000, 50000) 553,
  row 7 87 17 25 2 true [44.18, 183.6, 674.3] [285, 26, 20] [57558] 139000 1231 (7736, 2235) (100000, 22000, 50000) 647,
  row 8 87 17 25 3 true [50.35, 192.1, 200.9] [293, 21, 22] [49265, 13654, 15027] 147100 1013 (7843, 2127) (100000, 21500, 55000) 603,
  row 9 65 13 19 2 false [22.32, 47.81] [63, 10] [133714] 41700 559 (7529, 2442) (115000, 24000, 50000) 763,
  row 10 65 13 19 2 true [47.17, 33.03] [54, 16] [210859] 88700 705 (7842, 2128) (110000, 23000, 40000) 900,
  row 11 65 17 25 3 true [50.33, 172.2, 204] [290, 23, 21] [52889, 13136, 14458] 23000 972 (7997, 1973) (120000, 21000, 0) 1297,
  row 12 87 17 25 3 true [50.28, 191.6, 200.6] [293, 21, 22] [49404, 13634, 15006] 105700 1011 (7857, 2113) (100000, 18500, 0) 735]

namespace Entry
variable (x : Entry)
/-- The weight `τ`, `θ`, the peak, the smoothing width and the widths of the key, by the format. -/
def τ : ℕ := if x.format = 65 then 49 else 60
def θ : ℚ := if x.format = 65 then 44.76 else 54.9
def peak : ℕ := if x.format = 65 then 556 else 682
def smooth : ℕ := if x.format = 65 then 1183 else 941
def width : ℚ × ℚ := if x.format = 65 then (7.2, 1.475) else (1, 0.663)
/-- The variance of `Σ₀` on a polynomial of the second part with the total deviation `d`, at cells of 11 bits. Then `σ²` on both parts, and `ω²`. -/
def second (d : ℕ) : ℚ := d ^ 2 / x.key.T - 4092 ^ 2 / 12 - 256
def var : ℚ × ℚ := (x.dev.1 ^ 2 / x.key.T - 256, x.second x.dev.2.1)
def omega : ℚ := max (1200 ^ 2 / x.var.2) (32 * x.smooth ^ 2 / x.var.1)
/-- `Π₀ w²` at `n_o = 2` and `η = 0.9`, for the variance `v` and the width `w`. -/
def releases (v w : ℚ) : ℚ := x.key.pools / v * (x.key.bound + 2 * x.peak / 0.9) * x.key.leak * w ^ 2
/-- The two terms of (2′) times `ρ²` on both parts, for the key of `x` at the nonce of `y`, and their larger sum at `l` lives of all counts. -/
def parts (y : Entry) : List (ℚ × ℚ) := [(x.key.copies x.key.α x.width.1, x.releases y.var.1 x.width.1), (x.key.copies x.key.α x.width.2, x.releases y.var.2 x.width.2)]
def worst (y : Entry) (l : ℚ) : ℚ := ((x.parts y).map fun p => p.1 + l * p.2).foldr max 0
def inner : ℕ := ∑ z ∈ Icc 1 x.key.top, x.key.m.choose z * x.key.windows z
end Entry

/-- **The budget (2′)** holds on both parts of all rows, and the part with the larger sum has the printed terms. **Controls.** A second life of all counts takes it to 1.16 to 1.32, and the key of row 4 reads
1.06 at the nonce of row 11. -/
def Budgets : Prop := (∀ x ∈ table, x.worst x 1 ≤ 1 ∧ (∃ p ∈ x.parts x, p.1 + p.2 = x.worst x 1 ∧ round (10 ^ 4 * p.1) = x.terms.1 ∧ round (10 ^ 4 * p.2) = x.terms.2) ∧ x.worst x 2 ∈ Set.Icc 1.16 1.32) ∧
  ∀ x ∈ table, ∀ y ∈ table, x.number = 4 → y.number = 11 → round (100 * x.worst y 1) = 106
/-- **The keys.** Equation (1′) fixes the weights for `j = 1`, in multiples of `1/(2²⁴ D κ̄)`, on each row, and by section 1 of proofs/glaze-set-counts.md
whatever the other columns hold. With
these a rest has the printed variance, and weighted sums stay under `2⁵²` at the largest draw of Rime's
sampler, which is taken as given. Also `D` is 2,520 or 420, each variance passes four squared steps, the first width is 1 or more, and there are 28, 129 or 297 inner copies. The weights for several signers
are tested only through this variance, which moves little with them. -/
def Weights : Prop := ∀ x ∈ table, let κ := x.key
  (∃ W : ℕ → ℤ, let γ (z : ℕ) : ℚ := W z / κ.whole; κ.Balanced γ ∧ round (1000 * κ.variance γ κ.α) = x.rest ∧ κ.largest γ κ.α x.width.1 < 2 ^ 52 ∧ κ.largest γ κ.α x.width.2 < 2 ^ 52) ∧
  (∀ γ γ', κ.Balanced γ → κ.Balanced γ' → ∀ z ∈ Icc 1 κ.top, γ z = γ' z) ∧ κ.D ∈ [2520, 420] ∧ 1 ≤ x.width.1 ∧ x.inner ∈ [28, 129, 297] ∧
  ∀ z ∈ Icc 1 κ.top, 4 < Counted.Class.steps κ.α x.width.1 z ∧ 4 < Counted.Class.steps κ.α x.width.2 z
/-- **Ranges.** All rows have `ω² ≤ 1 - η`, `B ≤ 0.157`, `σ₂ ≤ σ₁ ≤ 6.2 σ₂` and the peak `⌈τ + θ √128⌉`. Rows 1 to 10 are centred, with `σ₂ ≤ σ₀₀ ≤ σ₁`, so `σ₂²` is the least variance of the second part. They have
`ω² ≤ 0.058`, `m₀ ≥ 4` and `σ₁ D B/√τ < 2^20.3`. -/
def Ranges : Prop := ∀ x ∈ table, x.omega ≤ 1 - 0.9 ∧ x.bt ≤ 1570 ∧ x.var.2 ≤ x.var.1 ∧ x.var.1 ≤ 6.2 ^ 2 * x.var.2 ∧ (x.peak - 1 - x.τ : ℚ) ^ 2 < 128 * x.θ ^ 2 ∧ 128 * x.θ ^ 2 ≤ (x.peak - x.τ : ℚ) ^ 2 ∧
  (x.number ≤ 10 → x.var.2 ≤ x.second x.dev.2.2 ∧ x.second x.dev.2.2 ≤ x.var.1 ∧ x.omega ≤ 0.058 ∧ 4 ≤ (702 * x.bt + 99999) / 100000 ∧
    (x.var.1 * (x.key.D * x.bt / 10 ^ 4) ^ 2 / x.τ) ^ 10 < 2 ^ 406)
/-- **Figures.** At 17 of 25 the numbers `N_t` begin 9, 576 and 10,080, and 82% of all sets have `t` from 5 to 7. The values `t p(t)` of row 4 are the printed ones. The one set in which a party is the lone honest
signer takes 0.0003 to 0.0021 of (2′), from the printed term. Forty heavy draws at the mean 0.56 have the bound `2⁻¹⁸⁸`. -/
def Figures : Prop := let N (t : ℕ) := Nat.choose 9 t * Nat.choose 16 (17 - t)
  [N 1, N 2, N 3] = [9, 576, 10080] ∧ round (100 * (N 5 + N 6 + N 7 : ℚ) / Nat.choose 25 17) = 82 ∧
  (∀ x ∈ table, x.number = 4 → (List.range' 1 9).map (fun t => round (100 * (t * x.key.share t))) = [42, 71, 88, 98, 101, 100, 99, 99, 104]) ∧
  (∀ x ∈ table, x.terms.2 / 10 ^ 4 * (1 - x.key.share 1) ^ 2 / x.key.leak ∈ Set.Icc 0.0003 0.0021) ∧ (0.56 * Real.exp 1 / 40) ^ 40 < 2⁻¹ ^ 188

end SetCounts
