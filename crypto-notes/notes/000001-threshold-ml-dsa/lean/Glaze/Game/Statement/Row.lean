import Glaze.Statement.CombTable
import Glaze.Statement.Latent
import Common.Dist

/-! # Glaze: rows, units, shells and the coin

Sections 2 to 4 and 7 of specs/glaze.md. Numbers that the specification derives by integer programs are roundings of
their real values here. -/
noncomputable section
namespace Glaze.Game
open Common MeasureTheory ProbabilityTheory

/-- A row of parameters: `T` of `N`, the total deviations of the two parts of the nonce, `B` in thousandths, `Λ` in hundredths of a
nat, the length of the chain of bits, the attempts in a block, and the variances of the key in units of `ρ²`: `α` for pieces,
`α₀` for the dealer's noise where the key is recentred, and `α₁, α₂, …` for the noises of groups by their size. -/
structure Row where
  (T N dev₁ dev₂ bt level chain K : ℕ) (α : ℚ := 1) (α₀ : Option ℚ := none) (groups : List ℚ := [])

/-- The rows of Tables 3 and 3a of proofs/glaze.md. -/
def rows : List Row := [
  ⟨5, 7, 115000, 20250, 91, 200, 12, 8, 3.703, none, [11.53, 6.393]⟩,
  ⟨6, 9, 117500, 20750, 103, 244, 13, 12, 4.836, none, [38.7, 11.95, 21.37]⟩,
  ⟨7, 10, 120000, 21250, 110, 279, 14, 18, 5.026, none, [20.09, 15.13, 19.52]⟩,
  ⟨8, 12, 122500, 22000, 119, 321, 15, 28, 6.701, none, [48.3, 23.83, 69.04, 27.44]⟩,
  ⟨9, 13, 125000, 22500, 125, 356, 16, 41, 6.746, none, [30.42, 28.65, 60.75, 28.86]⟩,
  ⟨11, 15, 127500, 23500, 136, 426, 18, 90, 6.828, none, [22.73, 34.7, 56.03, 30.06]⟩,
  ⟨13, 19, 132500, 24250, 152, 515, 21, 249, 10.17, some 100, [56.25, 73.44, 300.4, 244, 184.3, 65.51]⟩,
  ⟨14, 20, 132500, 24750, 157, 552, 22, 375, 10.21, some 100, [47.94, 80.72, 276.5, 253.5, 183.3, 65.95]⟩,
  ⟨8, 8, 115000, 20500, 89, 241, 13, 12, 1, none, []⟩, ⟨12, 12, 122500, 22000, 104, 342, 16, 35, 1, none, []⟩,
  ⟨16, 16, 127500, 23250, 116, 439, 19, 100, 1, none, []⟩, ⟨20, 20, 130000, 24500, 126, 531, 21, 296, 1, none, []⟩]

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
/-- The multiplier `m₀` of the relation. -/
def m₀ : ℕ := (702 * ρ.bt + 9999) / 10000
/-- The scale of `κ`, the pad and `B`. -/
def scale : ℝ := 9 ^ 6 * 6 / (ρ.m₀ * Real.log 2)
/-- `B` on that scale. -/
def b : ℤ := ⌊ρ.scale * ρ.bt / 1000⌋
/-- `B` as all steps read it. -/
def B : ℝ := ρ.b / ρ.scale
/-- `B²/2`, and the start and length of the window `[Λ, Λ + W)`, in units. -/
def half : ℤ := units (ρ.B ^ 2 / 2)
def start : ℤ := units (ρ.level / 100)
def window : ℤ := units 3.5
/-- The sum of the scores lies in the window. -/
def InWindow (v : Score) : Prop := ρ.start ≤ v.val ∧ v.val < ρ.start + window
/-- The deviations of one party's nonce. The second total holds the rounding of the cells. -/
def dev : ℝ × ℝ := (√(ρ.dev₁ ^ 2 / ρ.T), √((12 * ρ.dev₂ ^ 2 - ρ.T * 8184 ^ 2) / (12 * ρ.T)))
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
