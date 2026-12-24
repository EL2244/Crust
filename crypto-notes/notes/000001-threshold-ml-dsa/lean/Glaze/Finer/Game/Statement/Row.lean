import Glaze.Statement.CombTable
import Glaze.Statement.Latent
import Common.Dist
-- A copy of `Glaze.Game.Statement.Row` for cells of 11 bits and more signers.
/-! # Glaze: rows, units, shells and the coin

Sections 2 to 4, 7 and 13 of specs/glaze.md. Numbers that the specification derives by integer programs are roundings of
their real values here. -/
noncomputable section
namespace Glaze.Game
open Common MeasureTheory ProbabilityTheory

/-- A row of parameters: `T` of `N` with `T'` signers, the total deviations of the two parts of the nonce, `B` in ten-thousandths, `Λ` in
thousandths of a nat, the length of the chain of bits, the attempts in a block, the widths `ρ` for the two parts of the key, and the
variances in units of `ρ²`: `α` for pieces, `α₀` for the dealer's noise where the key is recentred, and `α₁, α₂, …` for the noises of groups
by their size. Given all estimates, the part of the key that `T - 1` parties lack has the deviations `ρ` over the root of the budget (`Statement/Grid`), which
are `ρ` at `T = N` and under 0.03% more at `T < N`. -/
structure Row where
  (T N T' dev₁ dev₂ bt level chain K : ℕ) (width : ℚ × ℚ) (α : ℚ := 1) (α₀ : Option ℚ := none) (groups : List ℚ := [])

/-- The rows for ML-DSA-65 in Tables 3b and 3e of proofs/glaze.md, with the variances of its Table 3a and the lengths of blocks in Table 3 of the
specification. All have `T < N`. The widths 7.2 and 1.475 are those of the hidden part of the key, given all estimates, where a key of ML-DSA-65 has 2.58 on both parts. -/
def rows : List Row := [
  ⟨17, 25, 18, 132500, 24000, 1399, 5583, 22, 372, (7.2, 1.475), 13.63, some 100, [87.2, 144.8, 927.6, 986.8, 1347, 917.8, 433.2, 115.5]⟩,
  ⟨13, 19, 13, 130000, 23500, 1515, 5141, 21, 222, (7.2, 1.475), 10.17, some 100, [56.25, 73.44, 300.4, 244, 184.3, 65.51]⟩,
  ⟨17, 25, 25, 122500, 22000, 931, 4435, 19, 95, (7.2, 1.475), 13.63, some 100, [87.2, 144.8, 927.6, 986.8, 1347, 917.8, 433.2, 115.5]⟩,
  ⟨13, 19, 19, 120000, 21250, 858, 3569, 16, 39, (7.2, 1.475), 10.17, some 100, [56.25, 73.44, 300.4, 244, 184.3, 65.51]⟩,
  ⟨5, 7, 5, 120000, 21000, 862, 1890, 12, 7, (7.2, 1.475), 3.703, none, [11.53, 6.393]⟩,
  ⟨5, 7, 6, 117500, 20500, 690, 1642, 11, 6, (7.2, 1.475), 3.703, none, [11.53, 6.393]⟩,
  ⟨5, 7, 7, 115000, 20250, 613, 1567, 11, 5, (7.2, 1.475), 3.703, none, [11.53, 6.393]⟩]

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
/-- The deviations of one party's nonce. The second total holds the rounding of the cells. -/
def dev : ℝ × ℝ := (√(ρ.dev₁ ^ 2 / ρ.T'), √((12 * ρ.dev₂ ^ 2 - ρ.T' * 4092 ^ 2) / (12 * ρ.T')))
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
