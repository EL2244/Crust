import Ml87.Glaze.Centred.Game.Statement.Rotation
import Ml87.Glaze.Groups.Statement.Key
-- A copy of `Ml87.Glaze.Joined.Statement.Line` for keys on small groups.
/-! # The joined form on small groups: rows, scale, comb, coin and the key check over the reals

Section 2 of specs/glaze-groups.md for the rows 140 to 149, and Table 2 of proofs/glaze-finished-coins.md for the rows 151 and 153. The rows 161 to 167 are
those of code/calc/variants/_groups_tail.py, with the number `v` of the rows 141, 142, 143 and 147. All else is
sections 2 and 3 of specs/glaze-joined.md. A *line* is a row with its class. Numbers that the specification derives by an integer program are roundings of their real values here, and `Statement/List` has the program. -/
noncomputable section
namespace Glaze.Game.Joined
open Common Finset Classical

/-- The further columns: the widening `m₁`, the reserve `D₀` in units of `10⁻⁴`, the slack in millions of units, the points of the comb, the number `v` of the floor on the length of a rest, the
multiplier `m₀` where it is a column (else 0), and the mode (0 ahead, 1 spared, 2 late). -/
structure Extra where (m₁ reserve millions comb floor multiplier mode : ℕ)
  deriving DecidableEq
/-- A row of the joined form with its key. The field `bt` holds `B` in units of `10⁻⁵` here, and `Row.m₀`, `scale`, `b`, `B`, `half` and `coin` are not read. -/
structure Line extends Row, Extra
  deriving DecidableEq
/-- `T`, `N`, `h`, the columns of a centred row, and the further ones. -/
def table : List ((ℕ × ℕ × ℕ) × Size × Extra) := [
  ((7, 10, 2), ⟨140, 7, 11, 102500, 25000, 50000, 3603, 885, 8, 2, 996⟩, ⟨123, 163, 781, 128, 2377, 0, 0⟩),
  ((17, 25, 3), ⟨141, 17, 11, 100000, 26000, 50000, 6411, 2486, 13, 12, 978⟩, ⟨137, 161, 1154, 128, 3598, 0, 0⟩),
  ((17, 25, 4), ⟨142, 17, 11, 105000, 25500, 60000, 5981, 2320, 13, 10, 984⟩, ⟨125, 161, 1093, 128, 3034, 0, 0⟩),
  ((17, 25, 5), ⟨143, 17, 11, 105000, 25500, 50000, 5718, 2219, 12, 9, 988⟩, ⟨121, 161, 1055, 128, 2736, 0, 0⟩),
  ((17, 25, 3), ⟨144, 25, 11, 100000, 24000, 50000, 2856, 1351, 10, 4, 1006⟩, ⟨49, 0, 699, 128, 440, 0, 0⟩),
  ((17, 25, 4), ⟨145, 25, 11, 100000, 24000, 50000, 2737, 1295, 9, 4, 1006⟩, ⟨44, 0, 687, 128, 404, 0, 0⟩),
  ((13, 19, 2), ⟨146, 13, 11, 102500, 25500, 50000, 5858, 1980, 12, 7, 988⟩, ⟨146, 162, 1076, 128, 3869, 0, 0⟩),
  ((13, 19, 3), ⟨147, 13, 11, 102500, 24500, 50000, 5343, 1807, 11, 6, 1002⟩, ⟨132, 162, 1004, 128, 2939, 0, 0⟩),
  ((7, 10, 3), ⟨148, 7, 11, 97500, 23500, 50000, 3510, 861, 8, 2, 1010⟩, ⟨120, 163, 770, 128, 1971, 0, 0⟩),
  ((17, 25, 4), ⟨149, 17, 11, 110000, 27000, 55000, 8191, 3171, 15, 25, 938⟩, ⟨173, 0, 1417, 128, 3034, 0, 0⟩),
  ((17, 25, 4), ⟨151, 21, 11, 102500, 24500, 50000, 3444, 1490, 10, 4, 1004⟩, ⟨70, 0, 762, 128, 764, 0, 0⟩),
  ((13, 19, 3), ⟨153, 16, 11, 100000, 24000, 50000, 3173, 1194, 9, 4, 1006⟩, ⟨80, 80, 732, 128, 837, 0, 0⟩),
  ((17, 25, 3), ⟨161, 17, 11, 110000, 27000, 55000, 7356, 2851, 14, 19, 944⟩, ⟨157, 161, 1299, 128, 3598, 44, 1⟩),
  ((17, 25, 4), ⟨162, 17, 11, 110000, 26500, 55000, 6871, 2669, 13, 15, 964⟩, ⟨144, 161, 1227, 128, 3034, 41, 1⟩),
  ((17, 25, 5), ⟨163, 17, 11, 110000, 26500, 55000, 6524, 2530, 13, 13, 964⟩, ⟨138, 161, 1176, 128, 2736, 39, 1⟩),
  ((13, 19, 3), ⟨164, 13, 11, 105000, 26000, 50000, 6010, 2032, 12, 8, 982⟩, ⟨148, 162, 1102, 128, 2939, 37, 1⟩),
  ((17, 25, 3), ⟨165, 17, 11, 110000, 26500, 55000, 7042, 2730, 14, 16, 964⟩, ⟨150, 161, 1253, 128, 3598, 45, 2⟩),
  ((17, 25, 4), ⟨166, 17, 11, 110000, 26500, 55000, 6471, 2510, 13, 13, 964⟩, ⟨135, 161, 1169, 128, 3034, 41, 2⟩),
  ((17, 25, 5), ⟨167, 17, 11, 110000, 26500, 50000, 6139, 2382, 13, 11, 966⟩, ⟨130, 161, 1121, 128, 2736, 39, 2⟩)]
/-- The widths of the key of a row. Both pairs lie below the 1.41 of a key of ML-DSA-87. -/
def widths (number : ℕ) : ℚ × ℚ := if number = 149 then (1, 0.663) else (0.7, 0.45)
/-- `α₁, …, α_m` by `T`, `N` and `h`: Table 2 of the specification. -/
def variances : List ((ℕ × ℕ × ℕ) × List ℚ) := [
  ((7, 10, 2), [18.52, 18.52, 52.38, 8.728]), ((7, 10, 3), [19.78, 16.22, 18.13, 19.47]),
  ((13, 19, 2), [54.66, 109.4, 772.9, 515.3, 772.9, 154.6, 51.53]), ((13, 19, 3), [56.69, 93.06, 247.7, 1101, 825.2, 110.1, 55.01]),
  ((17, 25, 3), [91.68, 201.2, 738.8, 4969, 6211, 1657, 2485, 709.8, 29.58]), ((17, 25, 4), [84.2, 184.8, 678.5, 1318, 6587, 2635, 2635, 188.2, 94.09]),
  ((17, 25, 5), [79.95, 175.5, 644.2, 1251, 1399, 5594, 2797, 799.1, 99.89])]
/-- The lines of the claims: each row of the table on its class. -/
def lines : List Line := table.map fun x => ⟨⟨x.2.1, x.1.1, x.1.2.1, widths x.2.1.number, x.1.2.2, none, (variances.lookup x.1).getD [], false⟩, x.2.2⟩
/-- The keys of these lines. A claim on a key reads `T`, `N`, `h`, the widths and the variances. -/
def keys : List Row := lines.map (·.toRow)
/-- The comb of 64 points, in the unit of scores (section 4 of proofs/glaze-lean.md). No row here takes it. -/
def shortComb : List ℕ := [
  3927599708, 5595215979, 12514039749, 16092576927, 21287963256, 26442310687, 30651793590, 36192126143, 40822341555, 45770255273, 51165414621, 55795028112,
  61254744501, 66345627256, 71396116803, 76988152972, 81948559695, 87545822628, 92902238229, 98225135647, 104002659922, 109240124282, 115135851100, 120618759588,
  126386346587, 132254029521, 137876483739, 144058564421, 149668864465, 156025111199, 161763337717, 168193232056, 174135333480, 180606126440, 186768261392, 193293010640,
  199662070964, 206270417459, 212828097776, 219548891480, 226282457750, 233138147200, 240042357285, 247049431230, 254124962263, 261296086854, 268547495021, 275893429296,
  283327671593, 290858528207, 298484119827, 306210092729, 314036704317, 321968475312, 330006782045, 338155764558, 346417425720, 354795942030, 363293637968, 371915102266,
  380662532120, 389541882352, 398552782642, 407713757321]

namespace Line
variable (L : Line)
/-- The multiplier `m₀`, the scale `S`, `B` on this scale, and `B` as all steps read it. -/
def m₀ : ℕ := if L.multiplier = 0 then (4017 * L.bt + 999999) / 10 ^ 6 else L.multiplier
def scale : ℝ := 6 * 2 ^ 21 / (L.m₀ * Real.log 2)
def b : ℤ := ⌊L.scale * L.bt / 10 ^ 5⌋
def B : ℝ := L.b / L.scale
/-- The widening `t`, the constant `C_t` in nats and in units, the bound `N₁` and the slack in units. -/
def t : ℝ := 2 ^ 21 * unit * L.m₁
def Ct : ℝ := 257 / 2 * Real.log (1 + L.t) - L.B ^ 2 / (2 * (1 + L.t))
def C : ℤ := units L.Ct
def N₁ : ℤ := (25998000 * L.b + 2 ^ 20 - 1) / 2 ^ 20
def slack : ℤ := L.millions * 10 ^ 6
/-- A uniform point of the comb. -/
def tooth : PMF ℕ := if L.comb = 64 then (Common.unif (Fin 64)).map (shortComb.getD · 0) else (Common.unif (Fin 128)).map (combIntegers.getD · 0)
/-- The coin `E = K ln 2 + ε_J` in units, with the bit `K < n`. `K` counts the leading ones of `n` fair bits. -/
def coin : PMF (ℤ × Bool) := do
  let bits ← Common.unif (Fin L.chain → Bool); let e ← L.tooth
  let K := ((List.ofFn bits).takeWhile id).length
  pure ((if K < L.chain then (K : ℤ) * (3 * 2 ^ 37) else L.far) + e, K < L.chain)
/-- What the key check reads, for the rest `x/D`: Glaze's check on `κ/√(1 + t)` and `B/√(1 + t)`. -/
def checked (x : Pair) (κ : Fin 128 → ℤ) : Checked 15 :=
  { L.toRow.checked x κ with kappa t := selfAdjoint κ t / (L.scale * √(1 + L.t)), len := L.B / √(1 + L.t) }
/-- The widened key check: both conditions on `Γ` hold for `(1 + t) Γ`, at the reserve of the line. -/
def Passes (x : Pair) (κ : Fin 128 → ℤ) : Prop := Short κ ∧ (L.checked x κ).Passes 60 54.9 (L.reserve / 10 ^ 4 / √(1 + L.t))
end Line

end Glaze.Game.Joined
