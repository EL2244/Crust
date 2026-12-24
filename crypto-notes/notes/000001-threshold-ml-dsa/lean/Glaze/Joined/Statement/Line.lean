import Glaze.Centred.Game.Statement.Rotation
/-! # The joined form: rows, scale, comb, coin and the key check over the reals

Sections 2 and 3 of specs/glaze-joined.md, for the rows 211 to 214 on ML-DSA-65. The key, its deal and the shells are those of `Glaze/Centred`. A *line* is a row of this form. Numbers that the
specification derives by an integer program are roundings of their real values here, and `Statement/List` has the program. -/
noncomputable section
namespace Glaze.Game.Joined
open Common Finset Classical

/-- The four further columns: the widening `m₁`, the reserve `D₀` in units of `10⁻⁴`, the slack in millions of units, and the points of the comb. -/
structure Extra where (m₁ reserve millions comb : ℕ)
  deriving DecidableEq
/-- A row of the joined form with its key. The field `bt` holds `B` in units of `10⁻⁵` here, and `Row.m₀`, `scale`, `b`, `B`, `half` and `coin` are not read. -/
structure Line extends Row, Extra
  deriving DecidableEq
/-- Table 1 of the specification on ML-DSA-65: `T`, `N`, the columns of a centred row, and the further ones. -/
def table : List (ℕ × ℕ × Size × Extra) := [
  (7, 10, ⟨211, 7, 11, 117500, 27000, 55000, 9225, 2262, 13, 10, 988⟩, ⟨320, 163, 1577, 128⟩),
  (13, 19, ⟨212, 13, 11, 130000, 29500, 60000, 12893, 4335, 18, 79, 895⟩, ⟨321, 260, 2145, 64⟩),
  (17, 25, ⟨213, 17, 11, 135000, 31000, 60000, 14828, 5692, 22, 306, 795⟩, ⟨315, 0, 2450, 64⟩),
  (17, 25, ⟨214, 25, 11, 125000, 28500, 55000, 7328, 3436, 16, 32, 946⟩, ⟨126, 0, 1288, 64⟩)]
/-- The lines of the claims: each row of the table on the key of its class, at the variances of the table and at those of key generation. -/
def lines : List Line := table.flatMap fun x => (classes.filter fun c => c.1 = x.1 ∧ c.2.1 = x.2.1).flatMap fun c => [false, true].map fun fixed =>
  ⟨⟨x.2.2.1, c.1, c.2.1, (7.2, 1.475), c.2.2.1.1, c.2.2.1.2.1, c.2.2.1.2.2, fixed⟩, x.2.2.2⟩
/-- The comb of 64 points, in the unit of scores (section 4 of proofs/glaze-lean.md). -/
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
def m₀ : ℕ := (4017 * L.bt + 999999) / 10 ^ 6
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
def checked (x : Pair) (κ : Fin 128 → ℤ) : Checked 11 :=
  { L.toRow.checked x κ with kappa t := selfAdjoint κ t / (L.scale * √(1 + L.t)), len := L.B / √(1 + L.t) }
/-- The widened key check: both conditions on `Γ` hold for `(1 + t) Γ`, at the reserve of the line. -/
def Passes (x : Pair) (κ : Fin 128 → ℤ) : Prop := Short κ ∧ (L.checked x κ).Passes 49 44.76 (L.reserve / 10 ^ 4 / √(1 + L.t))
end Line

end Glaze.Game.Joined
