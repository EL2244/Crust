import Glaze.Statement.CombTable
import Glaze.Statement.Latent
import Common.Dist
-- A copy of `Glaze.Game.Statement.Row` for lists of rows, files and three widths.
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

/-- The rows for ML-DSA-65 in Tables 1 and 2 of specs/glaze-centred.md, by their keys: `T`, `N`, the variances of Table 3a of proofs/glaze.md, and the rows. -/
def classes : List (ℕ × ℕ × (ℚ × Option ℚ × List ℚ) × List Size) := [
  (5, 7, (3.703, none, [11.53, 6.393]),
    [⟨1, 5, 11, 112500, 24000, 45000, 798, 1751, 11, 6, 4038⟩, ⟨101, 5, 10, 115000, 20250, 0, 910, 2000, 12, 8, 0⟩]),
  (6, 9, (4.836, none, [38.7, 11.95, 21.37]),
    [⟨2, 6, 11, 117500, 25000, 50000, 880, 2090, 12, 8, 3984⟩, ⟨102, 6, 10, 117500, 20750, 0, 1030, 2440, 13, 12, 0⟩]),
  (7, 10, (5.026, none, [20.09, 15.13, 19.52]),
    [⟨3, 7, 11, 115000, 25000, 50000, 969, 2465, 13, 12, 3997⟩, ⟨103, 7, 10, 120000, 21250, 0, 1100, 2790, 14, 18, 0⟩]),
  (8, 12, (6.701, none, [48.3, 23.83, 69.04, 27.44]),
    [⟨4, 8, 11, 120000, 25500, 50000, 1045, 2826, 14, 17, 3945⟩, ⟨104, 8, 10, 122500, 22000, 0, 1190, 3210, 15, 28, 0⟩]),
  (9, 13, (6.746, none, [30.42, 28.65, 60.75, 28.86]),
    [⟨5, 9, 11, 120000, 26000, 55000, 1106, 3161, 15, 24, 3906⟩, ⟨105, 9, 10, 125000, 22500, 0, 1250, 3560, 16, 41, 0⟩]),
  (11, 15, (6.828, none, [22.73, 34.7, 56.03, 30.06]),
    [⟨6, 11, 11, 125000, 27000, 50000, 1197, 3764, 17, 44, 3764⟩, ⟨106, 11, 10, 127500, 23500, 0, 1360, 4260, 18, 90, 0⟩]),
  (13, 19, (10.17, some 100, [56.25, 73.44, 300.4, 244, 184.3, 65.51]),
    [⟨7, 13, 11, 130000, 28000, 50000, 1327, 4518, 19, 95, 3553⟩, ⟨8, 14, 11, 125000, 26500, 55000, 1084, 3846, 17, 48, 3807⟩,
     ⟨9, 16, 11, 120000, 25500, 55000, 890, 3392, 16, 31, 3940⟩, ⟨10, 19, 11, 117500, 25000, 45000, 758, 3164, 15, 24, 3983⟩,
     ⟨107, 13, 10, 132500, 24250, 0, 1520, 5150, 21, 249, 0⟩, ⟨108, 19, 11, 120000, 21250, 0, 858, 3569, 16, 39, 0⟩]),
  (14, 20, (10.21, some 100, [47.94, 80.72, 276.5, 253.5, 183.3, 65.95]),
    [⟨11, 14, 11, 130000, 28000, 50000, 1384, 4881, 20, 136, 3554⟩, ⟨109, 14, 10, 132500, 24750, 0, 1570, 5520, 22, 375, 0⟩]),
  (17, 25, (13.63, some 100, [87.2, 144.8, 927.6, 986.8, 1347, 917.8, 433.2, 115.5]),
    [⟨12, 17, 11, 135000, 29000, 60000, 1533, 5930, 23, 388, 3212⟩, ⟨13, 18, 11, 130000, 28000, 50000, 1250, 5005, 20, 154, 3574⟩,
     ⟨14, 19, 11, 127500, 27500, 55000, 1107, 4570, 19, 100, 3645⟩, ⟨15, 21, 11, 125000, 26500, 50000, 961, 4189, 18, 68, 3824⟩,
     ⟨16, 25, 11, 122500, 26000, 50000, 810, 3877, 17, 50, 3892⟩, ⟨110, 18, 11, 132500, 24000, 0, 1399, 5583, 22, 372, 0⟩,
     ⟨111, 25, 11, 122500, 22000, 0, 931, 4435, 19, 95, 0⟩]),
  (8, 8, (1, none, []),
    [⟨17, 8, 11, 112500, 24000, 50000, 774, 2102, 12, 8, 4036⟩, ⟨112, 8, 10, 115000, 20500, 0, 890, 2410, 13, 12, 0⟩]),
  (12, 12, (1, none, []),
    [⟨18, 12, 11, 117500, 25500, 50000, 905, 2986, 15, 20, 3950⟩, ⟨113, 12, 10, 122500, 22000, 0, 1040, 3420, 16, 35, 0⟩]),
  (16, 16, (1, none, []),
    [⟨19, 16, 11, 122500, 26500, 50000, 1012, 3844, 17, 48, 3851⟩, ⟨114, 16, 10, 127500, 23250, 0, 1160, 4390, 19, 100, 0⟩]),
  (17, 17, (1, none, []),
    [⟨20, 17, 11, 125000, 26500, 55000, 1032, 4038, 18, 58, 3815⟩]),
  (20, 20, (1, none, []),
    [⟨21, 20, 11, 127500, 27500, 55000, 1094, 4635, 19, 106, 3664⟩, ⟨115, 20, 10, 130000, 24500, 0, 1260, 5310, 21, 296, 0⟩])]
/-- These 36 rows. The widths 7.2 and 1.475 are those of the hidden part of the key, where a key of ML-DSA-65 has 2.58 on both parts. -/
def table : List Row := classes.flatMap fun c => c.2.2.2.map fun z => ⟨z, c.1, c.2.1, (7.2, 1.475), c.2.2.1.1, c.2.2.1.2.1, c.2.2.1.2.2, false⟩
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
/-- Cells have 10 bits, and else 11. -/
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
