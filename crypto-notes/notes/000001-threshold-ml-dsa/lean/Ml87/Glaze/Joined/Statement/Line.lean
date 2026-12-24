import Ml87.Glaze.Centred.Game.Statement.Rotation
-- A copy of `Glaze.Joined.Statement.Line` at the constants of ML-DSA-87.
/-! # The joined form: rows, scale, comb, coin and the key check over the reals

Sections 2 and 3 of specs/glaze-joined.md, for the rows 201 to 207, 221, 222, 223 and 225 on ML-DSA-87. The key, its deal and the shells are those of `Ml87/Glaze/Centred`. A *line* is a row of this form. Numbers that the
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
/-- Table 1 of the specification on ML-DSA-87: `T`, `N`, the columns of a centred row, and the further ones. -/
def table : List (ℕ × ℕ × Size × Extra) := [
  (7, 10, ⟨201, 7, 11, 97500, 24000, 50000, 4646, 1141, 9, 3, 1008⟩, ⟨160, 164, 911, 128⟩),
  (13, 19, ⟨202, 13, 11, 105000, 25500, 50000, 6497, 2196, 12, 9, 988⟩, ⟨160, 162, 1167, 128⟩),
  (17, 25, ⟨203, 17, 11, 107500, 26500, 55000, 7438, 2883, 14, 18, 958⟩, ⟨157, 160, 1305, 128⟩),
  (13, 19, ⟨204, 19, 11, 102500, 24500, 55000, 3299, 1354, 10, 4, 1000⟩, ⟨67, 0, 746, 128⟩),
  (17, 25, ⟨205, 25, 11, 102500, 24500, 50000, 3670, 1733, 11, 6, 1000⟩, ⟨62, 0, 788, 128⟩),
  (17, 17, ⟨206, 17, 11, 100000, 25000, 50000, 5013, 1945, 11, 7, 996⟩, ⟨106, 161, 959, 128⟩),
  (5, 5, ⟨207, 5, 11, 95000, 23500, 45000, 3146, 647, 8, 2, 1010⟩, ⟨129, 163, 730, 128⟩),
  (17, 25, ⟨221, 17, 11, 102500, 25000, 55000, 5480, 2128, 12, 9, 996⟩, ⟨115, 161, 1023, 128⟩),
  (13, 19, ⟨222, 13, 11, 100000, 24500, 50000, 4745, 1606, 10, 5, 1000⟩, ⟨117, 162, 923, 128⟩),
  (7, 10, ⟨223, 7, 11, 97500, 23500, 50000, 3429, 842, 8, 2, 1010⟩, ⟨118, 163, 761, 128⟩),
  (17, 25, ⟨225, 25, 11, 100000, 24000, 50000, 2556, 1212, 9, 3, 1008⟩, ⟨44, 0, 670, 128⟩)]
/-- The widths of the key of a row. The rows from 221 on take the narrower key of Corollary A3. Both lie below the 1.41 of a key of ML-DSA-87. -/
def widths (number : ℕ) : ℚ × ℚ := if number < 221 then (1, 0.663) else (0.7, 0.45)
/-- For `T` and `N`, the variances of Table 3a of proofs/glaze.md in units of the squared widths. -/
def variances : List (ℕ × ℕ × ℚ × Option ℚ × List ℚ) := [
  (5, 5, 1, none, []), (7, 10, 5.026, none, [20.09, 15.13, 19.52]), (13, 19, 10.17, some 100, [56.25, 73.44, 300.4, 244, 184.3, 65.51]), (17, 17, 1, none, []),
  (17, 25, 13.63, some 100, [87.2, 144.8, 927.6, 986.8, 1347, 917.8, 433.2, 115.5])]
/-- The lines of the claims: each row of the table on the key of its class, and each row with `T < N` once more at variances rounded to multiples of `2⁻¹⁶`, which are those of the deal and of key generation. -/
def lines : List Line := table.flatMap fun x => (variances.filter fun c => c.1 = x.1 ∧ c.2.1 = x.2.1).flatMap fun c =>
  (if c.1 < c.2.1 then [false, true] else [false]).map fun fixed => ⟨⟨x.2.2.1, c.1, c.2.1, widths x.2.2.1.number, c.2.2.1, c.2.2.2.1, c.2.2.2.2, fixed⟩, x.2.2.2⟩
/-- The keys of these lines. A claim on a key reads `T`, `N`, the widths and the variances. -/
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
def checked (x : Pair) (κ : Fin 128 → ℤ) : Checked 15 :=
  { L.toRow.checked x κ with kappa t := selfAdjoint κ t / (L.scale * √(1 + L.t)), len := L.B / √(1 + L.t) }
/-- The widened key check: both conditions on `Γ` hold for `(1 + t) Γ`, at the reserve of the line. -/
def Passes (x : Pair) (κ : Fin 128 → ℤ) : Prop := Short κ ∧ (L.checked x κ).Passes 60 54.9 (L.reserve / 10 ^ 4 / √(1 + L.t))
end Line

end Glaze.Game.Joined
