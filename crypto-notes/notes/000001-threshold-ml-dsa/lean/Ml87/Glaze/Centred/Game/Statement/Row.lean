import Glaze.Statement.CombTable
import Glaze.Statement.Latent
import Ml87.Common.Dist
-- A copy of `Glaze.Centred.Game.Statement.Row` at the constants of ML-DSA-87.
/-! # Glaze: rows, units, shells and the coin

Sections 2 to 4, 7 and 13 of specs/glaze.md, and section 2 of specs/glaze-centred.md. Numbers that the specification derives by integer programs are roundings of
their real values here. -/
noncomputable section
namespace Glaze.Game
open Common MeasureTheory ProbabilityTheory

/-- The numbers of a row that are not those of its key: its number, the count `T'` of signers, the bits of a cell, the total deviations dev1, dev2 and dev0 of the nonce, `B` in
ten-thousandths, `Λ` in thousandths of a nat, the length of the chain of bits, the attempts in a block, and the bar of the test of a file. A *plain* row has dev0 = 0 and no bar. -/
structure Size where (number T' bits dev₁ dev₂ dev₀ bt level chain K bar : ℕ)
  deriving DecidableEq
/-- A row. Its key is `T` of `N`, with the widths `ρ` for the two parts and the variances in units of `ρ²`: `α` for pieces, `α₀` for the noise in `u₀` where the key is recentred, and
`α₁, α₂, …` for the noises of groups by their size. Given all estimates, the part of the key that `T - 1` parties lack has the deviations `ρ` over the root of
the budget (`Statement/Grid`), which are `ρ` at `T = N` and under 0.03% more at `T < N`. If `fixed` holds, the
variances are read in units of `2⁻¹⁶`, as key generation and the deal at `T < N` read them. -/
structure Row extends Size where
  (T N : ℕ) (width : ℚ × ℚ) (α : ℚ := 1) (α₀ : Option ℚ := none) (groups : List ℚ := []) (fixed : Bool := false)
  deriving DecidableEq
abbrev Row.size (ρ : Row) : Size := ρ.toSize
/-- The row with the key of `ρ` and the numbers `z`. -/
abbrev Row.sized (ρ : Row) (z : Size) : Row := { ρ with toSize := z }

/-- The rows for ML-DSA-87 in Tables 1 and 2 of specs/glaze-centred.md, by their keys: `T`, `N`, the widths, the variances of Table 3a of proofs/glaze.md, and the rows. -/
def classes : List (ℕ × ℕ × (ℚ × ℚ) × (ℚ × Option ℚ × List ℚ) × List Size) := [
  (13, 19, (1, 1), (10.17, some 100, [56.25, 73.44, 300.4, 244, 184.3, 65.51]),
    [⟨22, 13, 11, 110000, 25000, 50000, 966, 3312, 16, 28, 3770⟩, ⟨116, 13, 11, 115000, 22750, 0, 1115, 3812, 17, 59, 0⟩]),
  (17, 25, (1, 1), (13.63, some 100, [87.2, 144.8, 927.6, 986.8, 1347, 917.8, 433.2, 115.5]),
    [⟨23, 17, 11, 110000, 26500, 50000, 1100, 4297, 18, 76, 3402⟩, ⟨117, 17, 11, 120000, 23750, 0, 1287, 5006, 20, 228, 0⟩]),
  (17, 17, (1, 1), (1, none, []),
    [⟨24, 17, 11, 105000, 24000, 45000, 748, 2952, 15, 20, 3924⟩]),
  (13, 19, (1, 0.663), (10.17, some 100, [56.25, 73.44, 300.4, 244, 184.3, 65.51]),
    [⟨25, 13, 11, 105000, 23000, 45000, 715, 2468, 13, 12, 4005⟩, ⟨118, 13, 11, 112500, 21250, 0, 808, 2781, 14, 18, 0⟩,
     ⟨119, 19, 11, 105000, 19500, 0, 466, 1975, 12, 8, 0⟩]),
  (17, 25, (1, 0.663), (13.63, some 100, [87.2, 144.8, 927.6, 986.8, 1347, 917.8, 433.2, 115.5]),
    [⟨26, 17, 11, 110000, 24500, 45000, 806, 3175, 15, 25, 3858⟩, ⟨27, 25, 11, 100000, 21500, 45000, 452, 2212, 13, 9, 4064⟩,
     ⟨120, 17, 11, 120000, 22750, 0, 908, 3565, 16, 47, 0⟩, ⟨121, 25, 11, 107500, 20250, 0, 496, 2418, 13, 12, 0⟩]),
  (17, 17, (1, 0.663), (1, none, []),
    [⟨28, 17, 11, 105000, 22500, 40000, 550, 2189, 13, 9, 4032⟩, ⟨122, 17, 11, 110000, 20750, 0, 619, 2456, 13, 13, 0⟩])]
/-- These 14 rows. The widths lie below the 1.41 of a key of ML-DSA-87, so these are not keys of category 5. The whole key is wider than 1.41 on both parts. -/
def table : List Row := classes.flatMap fun c => c.2.2.2.2.map fun z => ⟨z, c.1, c.2.1, c.2.2.1, c.2.2.2.1.1, c.2.2.2.1.2.1, c.2.2.2.1.2.2, false⟩
/-- The rows of the claims: those of the table, and once more those with `T < N` at the variances of key generation. These are the variances at which
the specification's deal draws at `T < N`. -/
def rows : List Row := table ++ (table.filter fun ρ => ρ.T < ρ.N).map fun ρ => { ρ with fixed := true }

/-- The prime `P` of the scores. -/
abbrev prime : ℕ := 240 * 8380417 * 2 ^ 13 + 1
/-- A score as it is sent. -/
abbrev Score := ZMod prime
/-- A value in nats, rounded to the unit of scores. -/
def units (x : ℝ) : ℤ := round (x / unit)
/-- The slack of a proved score, about 0.0036 nat. -/
def slack : ℤ := 2141450960

namespace Row
variable (ρ : Row)
/-- `m = N - T + 1`, the number of parties that hold a piece. -/
def m : ℕ := ρ.N - ρ.T + 1
/-- The least number of honest signers in a set, since at most `T - 1` parties are corrupt. -/
def fewest : ℕ := ρ.T' - ρ.T + 1
/-- The multiplier `m₀` of the relation. -/
def m₀ : ℕ := (702 * ρ.bt + 99999) / 100000
/-- The scale of `κ`, the pad and `B`. -/
def scale : ℝ := 9 ^ 6 * 6 / (ρ.m₀ * Real.log 2)
/-- `B` on that scale. -/
def b : ℤ := ⌊ρ.scale * ρ.bt / 10000⌋
/-- `B` as all steps read it. -/
def B : ℝ := ρ.b / ρ.scale
/-- `B²/2`, and the start and length of the window `[Λ, Λ + W)`, in units. -/
def half : ℤ := units (ρ.B ^ 2 / 2)
def start : ℤ := units (ρ.level / 1000)
def window : ℤ := units 3.5
/-- The sum of the scores lies in the window. -/
def InWindow (v : Score) : Prop := ρ.start ≤ v.val ∧ v.val < ρ.start + window
/-- The row is centred. -/
def Centred : Prop := ρ.dev₀ ≠ 0
/-- Cells have 10 bits, and else 11. All rows of the table have 11. -/
def ten : Bool := ρ.bits = 10
/-- The width of a cell. -/
def cell : ℕ := if ρ.ten then 8184 else 4092
/-- The deviation of one party on a polynomial of the second part with the total `d`, which holds the rounding of the cells. -/
def second (d : ℕ) : ℝ := √((12 * d ^ 2 - ρ.T' * ρ.cell ^ 2) / (12 * ρ.T'))
/-- The deviations of one party's nonce on the two parts, and on the first polynomial of the second part. -/
def dev : ℝ × ℝ := (√(ρ.dev₁ ^ 2 / ρ.T'), ρ.second ρ.dev₂)
def devZero : ℝ := ρ.second (if ρ.dev₀ = 0 then ρ.dev₂ else ρ.dev₀)
/-- The value that takes the place of `K ln 2` in the coin if all bits of its chain are one. -/
def far : ℤ := (ρ.start + window / 2 + prime / 2) % prime
/-- The coin `E = K ln 2 + ε_J` in units, with the bit `K < n`. `K` counts the leading ones of `n` fair bits. -/
def coin : PMF (ℤ × Bool) := do
  let bits ← Common.unif (Fin ρ.chain → Bool); let J ← Common.unif (Fin 128)
  let K := ((List.ofFn bits).takeWhile id).length
  pure ((if K < ρ.chain then (K : ℤ) * (3 * 2 ^ 37) else ρ.far) + combIntegers.getD J 0, K < ρ.chain)
end Row

/-! ## Shells -/
/-- The levels of the 64 ends. -/
def levelAt (s : ℕ) : ℝ :=
  if s = 0 then 2⁻¹ ^ 78 else if s ≤ 31 then s / 32 else if s ≤ 62 then 31 / 32 + (s - 31) / 1024 else 1 - 2⁻¹ ^ 78
/-- The end `E_s`, a quantile of the chi distribution with 257 degrees of freedom. -/
def endAt (s : ℕ) : ℝ := sInf {r | levelAt s ≤ (chiLaw 257).real (Set.Iic r)}
/-- The radius within shell `s`. -/
def within (s : ℕ) : Measure ℝ := (chiLaw 257)[|Set.Ico (endAt s) (endAt (s + 1))]
/-- The shell that two shifted indices name. -/
def shell (j j' : ZMod 32) : ℕ := if j.val < 31 then j.val else 31 + j'.val
/-- The ends of a shell on the scale `2¹⁰`, rounded outward. -/
def lowEnd (s : ℕ) : ℤ := ⌊2 ^ 10 * endAt s⌋
def highEnd (s : ℕ) : ℤ := ⌈2 ^ 10 * endAt (s + 1)⌉

end Glaze.Game
