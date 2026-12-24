import Glaze.Joined.Statement.List
import Glaze.Counted.Statement.Rules
/-! # Glaze, joined and counted: the rows

Tables 1 to 3 of proofs/glaze-counted.md, and some conditions of its sections 5 and 6 as arithmetic on them. The claims hold for all fourteen rows. Of Table 3 only `ω²`, `ε` and `Λ_r` are held. No key is drawn here, and no
game reads these claims. -/
noncomputable section
namespace Glaze.Game.Joined.Counted
open Finset

/-- The class of a key, with the counts (Table 1): `T`, `N`, `h`, the variances `α_z` on both parts, `a_d`, `2²⁴ γ_(z,j)` for `j ≥ 2`, the form, `n_P`, `A` and `U`. -/
structure Class where (T N h : ℕ) (α α' : List ℚ) (a many : List ℤ) (early : Bool) (pools most bound : ℕ)
/-- What the tables print: the two terms of (2′) on both parts in units of `10⁻⁴`, the variance of a rest on both parts in thousandths, `100 log₂` of `Q_e` and `Q_r`, `m₀` and `b`, `10⁵ ω²`, `-10 log₂ ε` and `1000 Λ_r`. -/
structure Printed where (terms : ℕ × ℕ × ℕ × ℕ) (rest : ℕ × ℕ) (Qe Qr m₀ b ω ε Λ : ℕ)
/-- A row: the class, the columns of the joined form (Table 2) and the printed figures. -/
structure Record where (key : Class) (size : Size) (extra : Extra) (printed : Printed)
def table : List Record := [
  ⟨⟨17, 25, 3, [52.76, 131.4, 226.4], [50.76, 126.4, 217.9], [282, 29, 18], [66813, 11148, 12269], true, 1, 8190, 22900⟩,
    ⟨171, 17, 11, 120000, 27500, 55000, 10174, 2519, 13, 13, 976⟩, ⟨120, 0, 1469, 64⟩, ⟨(8156, 1838, 8476, 1517), (895, 862), 3304, 2891, 41, 45046, 5286, 347, 1⟩⟩,
  ⟨⟨17, 25, 3, [52.73, 132.9, 228.1], [49.99, 126, 216.3], [283, 29, 18], [66098, 11250, 12382], true, 1, 8184, 24000⟩,
    ⟨172, 17, 11, 120000, 28500, 55000, 10049, 2488, 13, 12, 974⟩, ⟨120, 0, 1452, 64⟩, ⟨(8098, 1896, 8541, 1453), (904, 857), 3304, 2898, 41, 44493, 5286, 339, 1⟩⟩,
  ⟨⟨17, 25, 3, [82.51, 69.95, 643.6], [78.23, 66.32, 610.2], [251, 53, 6], [119302, 3652, 4020], false, 1, 8184, 9700⟩,
    ⟨173, 17, 11, 125000, 28500, 55000, 8851, 3418, 16, 31, 946⟩, ⟨186, 197, 1518, 64⟩, ⟨(7542, 2453, 7955, 2040), (740, 701), 3304, 2767, 36, 44631, 4872, 258, 1⟩⟩,
  ⟨⟨17, 25, 2, [56.39, 110.7, 969.8], [53.21, 104.5, 915], [267, 40, 13], [90632], true, 1, 8190, 19400⟩,
    ⟨174, 17, 11, 120000, 27500, 55000, 10899, 2706, 13, 15, 976⟩, ⟨133, 0, 1564, 64⟩, ⟨(7447, 2548, 7891, 2102), (1036, 978), 3304, 2867, 44, 44966, 5286, 388, 1⟩⟩,
  ⟨⟨17, 25, 2, [141.9, 60.67, 11260], [133.3, 56.98, 10570], [234, 65, 1], [148072], false, 1, 8184, 9100⟩,
    ⟨175, 17, 11, 125000, 28000, 55000, 8976, 3466, 16, 33, 958⟩, ⟨191, 0, 1537, 64⟩, ⟨(6792, 3203, 7232, 2763), (752, 707), 3304, 2758, 37, 44038, 4872, 261, 1⟩⟩,
  ⟨⟨13, 19, 2, [50.16, 34.22], [47.19, 32.19], [54, 16], [213969], true, 1, 16380, 107600⟩,
    ⟨176, 13, 11, 112500, 26000, 55000, 8408, 1669, 11, 5, 1002⟩, ⟨107, 198, 1216, 64⟩, ⟨(7532, 2462, 8007, 1988), (734, 690), 2873, 2583, 34, 44892, 4600, 259, 1⟩⟩,
  ⟨⟨13, 19, 2, [15.4, 119], [13.62, 105.3], [73, 4], [59170], false, 1, 8184, 28400⟩,
    ⟨177, 13, 11, 112500, 26500, 40000, 6934, 2339, 13, 11, 1000⟩, ⟨169, 198, 1231, 64⟩, ⟨(6310, 3683, 7134, 2859), (498, 441), 2773, 2391, 28, 44955, 4600, 257, 1⟩⟩,
  ⟨⟨7, 10, 2, [26.37, 18.97], [21.35, 15.36], [3, 1], [641147], true, 64, 16383, 183400⟩,
    ⟨178, 7, 11, 110000, 25500, 50000, 8544, 1182, 9, 3, 1006⟩, ⟨149, 198, 1223, 64⟩, ⟨(4680, 5316, 5780, 4215), (1490, 1207), 2691, 2478, 35, 44314, 2590, 257, 1⟩⟩,
  ⟨⟨17, 25, 3, [41.58, 141.7, 168.4], [51.43, 175.3, 208.3], [290, 23, 21], [53332, 13073, 14388], true, 1, 16384, 172000⟩,
    ⟨181, 17, 11, 95000, 24000, 45000, 5521, 1393, 10, 4, 1008⟩, ⟨63, 198, 888, 64⟩, ⟨(9694, 300, 7837, 2157), (802, 992), 3404, 3153, 23, 43575, 5337, 258, 8⟩⟩,
  ⟨⟨17, 25, 3, [45.12, 102.1, 198.9], [53.85, 121.8, 237.4], [280, 31, 17], [71677, 10453, 11505], false, 1, 16380, 110300⟩,
    ⟨182, 17, 11, 102500, 25500, 40000, 4736, 1836, 11, 6, 990⟩, ⟨99, 122, 922, 128⟩, ⟨(9744, 248, 8166, 1828), (735, 877), 3404, 3089, 20, 42987, 4584, 259, 5⟩⟩,
  ⟨⟨17, 25, 2, [45.07, 80.4, 801], [59.36, 105.9, 1055], [265, 42, 12], [95026], true, 1, 8192, 88100⟩,
    ⟨183, 17, 11, 95000, 24000, 45000, 5588, 1385, 10, 4, 1008⟩, ⟨66, 198, 892, 64⟩, ⟨(9621, 374, 7305, 2690), (778, 1024), 3304, 3056, 23, 44104, 5337, 258, 4⟩⟩,
  ⟨⟨17, 25, 2, [81.02, 47.95, 2778], [120.2, 71.12, 4120], [239, 61, 3], [138370], false, 1, 8190, 56500⟩,
    ⟨184, 17, 11, 100000, 24500, 45000, 4819, 1869, 11, 7, 1004⟩, ⟨99, 122, 932, 128⟩, ⟨(9526, 469, 6423, 3572), (579, 859), 3304, 2992, 20, 43740, 4817, 259, 3⟩⟩,
  ⟨⟨13, 19, 2, [27.64, 29.33], [34.45, 36.57], [57, 14], [182864], true, 1, 16384, 337500⟩,
    ⟨185, 13, 11, 92500, 23000, 45000, 4237, 836, 8, 2, 1014⟩, ⟨49, 198, 726, 64⟩, ⟨(9694, 301, 7776, 2219), (523, 652), 2873, 2719, 18, 42730, 4305, 258, 1⟩⟩,
  ⟨⟨13, 19, 2, [17.1, 37.46], [22.46, 49.2], [63, 10], [129950], false, 1, 16384, 180000⟩,
    ⟨186, 13, 11, 95000, 21500, 70000, 3901, 1318, 10, 4, 1016⟩, ⟨95, 122, 815, 128⟩, ⟨(9701, 292, 7387, 2607), (434, 570), 2873, 2628, 16, 44260, 4215, 258, 1⟩⟩]

namespace Class
variable (κ : Class)
/-- `m`, `D`, the windows `ω_z` of a set of `z` parties, the windows `κ_z` that hold one member, and `z₀`. -/
def m : ℕ := κ.N - κ.T + 1
def D : ℕ := (Icc 1 κ.m).lcm id
def windows (z : ℕ) : ℕ := if z ≤ κ.h then 1 else z / z.gcd κ.h
def fold (z : ℕ) : ℕ := if z ≤ κ.h then 1 else κ.h / z.gcd κ.h
def top : ℕ := κ.α.length
/-- `p(t)`, and the sum of `N_t w_t` over the counts `t` of honest signers. -/
def share (t : ℕ) : ℚ := (∑ d ∈ range κ.top, κ.a.getD d 0 * (κ.m - t).choose d : ℤ) / κ.D
def leak : ℚ := ∑ t ∈ Icc 1 κ.m, (κ.m.choose t * (κ.T - 1).choose (κ.T - t) : ℕ) * ((1 - t * κ.share t) ^ 2 / t)
/-- The weight `γ_(z,j)`, where `W` holds those for `j = 1`. -/
def weight (W : ℕ → ℚ) (z j : ℕ) : ℚ := if j = 1 then W z else if z ≤ min κ.h 3 then κ.many.getD (z + j - 4) 0 / 2 ^ 24 else 0
/-- **Equation (1′).** -/
def Balanced (W : ℕ → ℚ) : Prop := ∀ t ∈ Icc 1 κ.m,
  ∑ z ∈ Icc 1 κ.top, ∑ j ∈ Icc 1 z, (κ.fold z * (t - 1).choose (j - 1) * (κ.m - t).choose (z - j) : ℕ) * κ.weight W z j = κ.share t
/-- The sum over the copies in one rest of `f z γ`, and the variance of a rest over `ρ²`. -/
def overRest (W : ℕ → ℚ) (f : ℕ → ℚ → ℚ) : ℚ := ∑ z ∈ Icc 1 κ.top, ∑ j ∈ Icc 1 z, (κ.fold z * (κ.T - 1).choose (j - 1) * (κ.N - κ.T).choose (z - j) : ℕ) * f z (κ.weight W z j)
def variance (W : ℕ → ℚ) (α : List ℚ) : ℚ := κ.overRest W fun z γ => γ ^ 2 * α.getD (z - 1) 0
/-- The variance of a copy in squared steps of `2⁻⁵`, on a part of width `w`, and the first term of (2′) times `w²`. -/
def steps (α : List ℚ) (w : ℚ) (z : ℕ) : ℕ := ⌈1024 * α.getD (z - 1) 0 * w ^ 2⌉₊
def copies (α : List ℚ) (w : ℚ) : ℚ := ∑ z ∈ Icc 1 κ.top, (κ.m.choose z * κ.windows z : ℕ) * (1024 * w ^ 2) / (steps α w z - 4)
/-- The unit `2²⁴ D κ̄` of the weights, and a weighted sum in this unit at the largest draws, `262 · 2^j` for a variance up to `496 · 4^j`. This largest draw is that of Rime's sampler, taken as given. -/
def whole : ℕ := 2 ^ 24 * κ.D * (Icc 1 κ.top).lcm κ.fold
def largest (W : ℕ → ℚ) (α : List ℚ) (w : ℚ) : ℚ := κ.overRest W fun z γ => |γ| * κ.whole * (262 * 2 ^ Nat.clog 4 ((steps α w z + 495) / 496))
end Class

namespace Record
variable (x : Record)
/-- The rows from 181 on have the format of ML-DSA-87. Weight, peak, smoothing width and the widths of the key follow from the format. -/
def wide : Bool := x.size.number < 180
def τ : ℕ := if x.wide then 49 else 60
def peak : ℕ := if x.wide then 556 else 682
def smooth : ℕ := if x.wide then 1183 else 941
def width : ℚ × ℚ := if x.wide then (7.2, 1.475) else (1, 0.663)
/-- The rules of the row, on two lanes, and its columns as a line of the joined form. -/
def count : Count := { early := x.key.early, pools := x.key.pools, most := x.key.most, lanes := 2, bound := x.key.bound }
def line : Line := ⟨{ toSize := x.size, T := x.key.T, N := x.key.N, width := x.width }, x.extra⟩
def Qe : ℕ := x.count.Qe x.key.T x.key.N
def Qr : ℕ := x.count.Qr x.key.T x.key.N x.τ
/-- The least variance of `Σ₀` on each part, `ω²`, and `Π₀ w²` at `η_s = 0.9` for the variance `v`. -/
def var : ℚ × ℚ := (x.size.dev₁ ^ 2 / x.key.T - 256, min x.size.dev₂ x.size.dev₀ ^ 2 / x.key.T - 4092 ^ 2 / 12 - 256)
def omega : ℚ := max (1200 ^ 2 / x.var.2) (32 * x.smooth ^ 2 / x.var.1)
def releases (v w : ℚ) : ℚ := x.key.pools / v * (x.key.bound + x.count.lanes * x.peak / 0.9) * x.key.leak * w ^ 2
/-- The two terms of (2′) on the first part and on the second. -/
def terms : ℚ × ℚ × ℚ × ℚ :=
  (x.key.copies x.key.α x.width.1, x.releases x.var.1 x.width.1, x.key.copies x.key.α' x.width.2, x.releases x.var.2 x.width.2)
end Record

/-- **The budget (2′)** holds on both parts, with the terms that Table 1 prints. **Control.** With a second life of all marks it reads 1.18 to 1.54. -/
def Budget : Prop := ∀ x ∈ table, let (c, r, c', r') := x.terms; let p := x.printed.terms; let Near (y : ℚ) (n : ℕ) := |10 ^ 4 * y - n| ≤ 1 / 2
  c + r ≤ 1 ∧ c' + r' ≤ 1 ∧ Near c p.1 ∧ Near r p.2.1 ∧ Near c' p.2.2.1 ∧ Near r' p.2.2.2 ∧ max (c + 2 * r) (c' + 2 * r') ∈ Set.Icc 1.18 1.54
/-- **The key.** Equation (1′) fixes the weights for `j = 1`, in multiples of `1/(2²⁴ D κ̄)`, on each row, and by section 1 of proofs/glaze-set-counts.md
whatever the other columns hold. With
these weights a rest has the variance that Table 1 prints, and weighted sums stay under `2⁵²`.
Also `D ≤ 2,520`, each variance passes four squared steps, and the first width is 1 or more. This is arithmetic, and the weights for several signers are tested only through this variance. -/
def Keys : Prop := ∀ x ∈ table, let κ := x.key
  (∃ W : ℕ → ℤ, let γ (z : ℕ) : ℚ := W z / κ.whole; κ.Balanced γ ∧ |1000 * κ.variance γ κ.α - x.printed.rest.1| ≤ 1 / 2 ∧ |1000 * κ.variance γ κ.α' - x.printed.rest.2| ≤ 1 / 2 ∧
    κ.largest γ κ.α x.width.1 < 2 ^ 52 ∧ κ.largest γ κ.α' x.width.2 < 2 ^ 52) ∧ (∀ γ γ', κ.Balanced γ → κ.Balanced γ' → ∀ z ∈ Icc 1 κ.top, γ z = γ' z) ∧
  κ.D ≤ 2520 ∧ κ.D.Coprime 1048573 ∧ 1 ≤ x.width.1 ∧ ∀ z ∈ Icc 1 κ.top, 4 < Class.steps κ.α x.width.1 z ∧ 4 < Class.steps κ.α' x.width.2 z
/-- **The counts.** The logarithms of `Q_e` and `Q_r` are those of Table 1, to the nearest hundredth. A pool is a whole number of blocks, and on the rows with one pool the floor of `U/τ` lies between 185 and
5,625. This is arithmetic. -/
def Figures : Prop := ∀ x ∈ table, let Near (Q n : ℕ) := 2 ^ (2 * n - 1) ≤ Q ^ 200 ∧ Q ^ 200 ≤ 2 ^ (2 * n + 1)
  Near x.Qe x.printed.Qe ∧ Near x.Qr x.printed.Qr ∧ x.size.K ∣ x.key.most ∧ x.key.most ≤ 2 ^ 14 ∧ (x.key.pools = 1 → x.key.bound / x.τ ∈ Icc 185 5625)
/-- **Ranges.** Follow gives `m₀` and `b` of Table 2, and `T' = T ≤ 17`, `4 ≤ m₀`, `b ≤ 45,200`, `N₁ ≤ 1,120,700` and `s_max < 2³²` hold. The number `ω²` is that of Table 3, rounded down, and lies under 0.096, so `ω² ≤ 1 - η_s`.
The widths meet (R4). -/
def Ranges : Prop := ∀ x ∈ table, let f := x.line.follow
  f.m₀ = x.printed.m₀ ∧ f.b = x.printed.b ∧ x.size.T' = x.key.T ∧ x.key.T ≤ 17 ∧ 4 ≤ f.m₀ ∧ f.b ≤ 45200 ∧ f.N₁ ≤ 1120700 ∧ x.line.slack < 2 ^ 32 ∧
  ⌊10 ^ 5 * x.omega⌋ = x.printed.ω ∧ x.omega < 0.096 ∧ x.size.dev₂ ≤ x.size.dev₀ ∧ x.size.dev₀ ≤ x.size.dev₁ ∧ x.var.1 ≤ 6.2 ^ 2 * x.var.2

end Glaze.Game.Joined.Counted
