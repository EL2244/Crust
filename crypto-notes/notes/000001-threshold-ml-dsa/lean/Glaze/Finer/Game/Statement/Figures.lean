import Glaze.Finer.Game.Statement
import Glaze.Finer.Game.Statement.Rotation
-- A copy of `Glaze.Game.Statement.Figures` for cells of 11 bits and more signers.
/-! # Glaze: the figures of the bound

The proof in proofs/glaze.md computes four figures by programs. Here they are claims on the exact distributions of `Statement/Terms`, for each row and for
each rotation that is near Haar, the printed one among them. `Reading` then reads the bound over the ideal check at the caps.

Not covered here.
* `R`, a fifth figure. By the estimates of proofs/glaze.md (Tables 3d and 3e), over 99% of the deals pass the key check with the `κ` of the reference code.
  `Statement/KeyRate` bounds `R` in real arithmetic, by larger numbers. The bound says nothing from `R = 2¹⁹²` on.
* The terms of the pool and of the argument, which `Statement/Whole` adds, and those of the engine and of the signers' samplers. With
  the samplers proofs/glaze.md has under 0.5 bit. Without them it prints at most 0.42 bit, row by row, where `Reading` has 0.43 for all rows and with the cap of the loop.
* The cost of heavy draws. A run at the caps makes one with a chance of at most 0.243. The mass `spill` that a sampler leaves out is free here.
  `Statement/Heavy` writes out a sampler with `2⁻²⁷²`. -/
noncomputable section
namespace Glaze.Game
open Real

/-- The tables `LOW` and `HIGH` of section 4 of specs/glaze.md, as the reference code prints them. -/
def lowTable : List ℕ := [9725, 15065, 15296, 15449, 15569, 15669, 15756, 15835, 15908, 15977, 16042, 16104, 16164, 16223, 16280, 16337, 16394,
  16451, 16508, 16566, 16625, 16686, 16749, 16815, 16885, 16959, 17041, 17131, 17234, 17357, 17517, 17761, 17771, 17782,
  17793, 17804, 17816, 17828, 17840, 17853, 17867, 17881, 17895, 17910, 17926, 17942, 17959, 17977, 17996, 18017, 18038,
  18061, 18086, 18113, 18142, 18174, 18210, 18251, 18299, 18356, 18428, 18526, 18685]
def highTable : List ℕ := [15066, 15297, 15450, 15570, 15670, 15757, 15836, 15909, 15978, 16043, 16105, 16165, 16224, 16281, 16338, 16395, 16452,
  16509, 16567, 16626, 16687, 16750, 16816, 16886, 16960, 17042, 17132, 17235, 17358, 17518, 17762, 17772, 17783, 17794,
  17805, 17817, 17829, 17841, 17854, 17868, 17882, 17896, 17911, 17927, 17943, 17960, 17978, 17997, 18018, 18039, 18062,
  18087, 18114, 18143, 18175, 18211, 18252, 18300, 18357, 18429, 18527, 18686, 24163]
/-- `m₀`, `b`, `half_b2` and `level` of each row, as the test vectors list them. -/
def derivedTable : List (ℕ × ℤ × ℤ × ℤ) := [(10, 64357, 5821106275, 3321033535537), (11, 63357, 6826349594, 3058110945047),
  (7, 61183, 2577932619, 2638148617250), (7, 56385, 2189460907, 2123010691086), (7, 56648, 2209933414, 1124261755716),
  (5, 63483, 1416018209, 976739578247), (5, 56398, 1117587050, 932126016512)]

/-- **The printed ends are the quantiles**, rounded outward at ten bits. -/
def Tables : Prop := ∀ s < 63, lowEnd s = lowTable.getD s 0 ∧ highEnd s = highTable.getD s 0
/-- **The roundings that the rows use are the numbers of the test vectors.** -/
def Derived : Prop := rows.map (fun ρ => (ρ.m₀, ρ.b, ρ.half, ρ.start)) = derivedTable ∧ Row.window = 2081966214290
/-- Nats with 64 bits after the point, in units of scores (section 3 of the specification). -/
def fixedUnits (x : ℕ) : ℕ := (x * (2 * 3 * 2 ^ 37) / 12786308645202655660 + 1) / 2
/-- The integer program of sections 3 and 13 for `m₀`, `b`, `half_b2` and `level`. -/
def Row.program (ρ : Row) : ℕ × ℤ × ℤ × ℤ :=
  let mul (a b : ℕ) := (a * b + 2 ^ 63) / 2 ^ 64; let div (a b : ℕ) := a * 2 ^ 64 / b
  let S := div (9 ^ 6 * 6 * 2 ^ 64) (ρ.m₀ * 12786308645202655660); let b := mul S (ρ.bt * 2 ^ 64 / 10000) / 2 ^ 64
  let B := div (b * 2 ^ 64) S
  (ρ.m₀, b, fixedUnits (mul B B / 2), fixedUnits (ρ.level * 2 ^ 64 / 1000))
/-- **The integer programs give the same numbers.** -/
def Programmed : Prop := rows.map Row.program = derivedTable ∧ fixedUnits (350 * 2 ^ 64 / 100) = 2081966214290
/-- **The four figures.** `Z - 1` is at most `0.243 · 2⁻⁷²`. A wrap has a chance of at most `2⁻²¹²`, a failed honest proof `2⁻¹⁶⁹`, and an
entry of the direction beyond four digits `2⁻¹⁸⁵`. The words at which the rotation misses its bounds are counted in these figures. The proof in proofs/glaze.md
counts them apart, at `2^-169.9`, and prints `2⁻¹⁷⁵` for a failed proof without them, or `2⁻¹⁸⁵` at 5 of 7. It prints 0.104 to 0.244 for `2⁷² (Z - 1)`, row by
row. The largest of these exceeds 0.243 because of a wider margin:
it allows the score of each cheater a margin of 0.0038 nat, and the proof here needs under 0.00368, the slack and a distance that falls with `B`. -/
def Figured : Prop := ∀ R : Rotation, R.NearHaar → ∀ ρ ∈ rows,
  Chances ρ R (1 + 0.243 / 2 ^ 72) (2⁻¹ ^ 212) (2⁻¹ ^ 169) (2⁻¹ ^ 185)
/-- **The figures hold for the printed programs.** -/
def SpecFigured : Prop := ∀ ρ ∈ rows, Chances ρ .spec (1 + 0.243 / 2 ^ 72) (2⁻¹ ^ 212) (2⁻¹ ^ 169) (2⁻¹ ^ 185)
/-- **Some rotation is near Haar**, with no program: a Haar matrix that is rounded at 40 bits. This is a check on the premise alone. -/
def HaarExists : Prop := ∃ R : Rotation, R.NearHaar
/-- **Control.** The identity is not near Haar. -/
def StillFails : Prop := ¬ (⟨Unit, pure (), fun _ => .refl ℝ _, fun _ i j => if i = j then 2 ^ 40 else 0⟩ : Rotation).NearHaar

/-- The figures above, the order 5,975, the caps on attempts and releases, and a loop of 57,000 to `2¹⁶` rounds. Lemma 9 (d) of proofs/glaze.md bounds all loops jointly, at
`2¹¹ Qa + 2¹⁸` rounds, and pays a term. Here the cap on each loop is a factor that holds at any share of admissible challenges: on one opened sum in sixteen steering takes the first
admissible challenge, so a round ends the loop with a chance of at least 1/1,025 under a good matrix. The forger makes up to `2²² Qa` further calls and a little more. -/
structure Numbers.AtCaps (n : Numbers) : Prop where
  figures : n.Z = 1 + 0.243 / 2 ^ 72 ∧ n.tail = 2⁻¹ ^ 212 ∧ n.fail = 2⁻¹ ^ 169 ∧ n.long = 2⁻¹ ^ 185 ∧ n.α = 5975
  counts : n.Qa ≤ 2 ^ 72 ∧ n.Qs ≤ 2 ^ 64 ∧ 57000 ≤ n.L ∧ n.L ≤ 2 ^ 16 ∧ n.calls ≤ 2 ^ 180 ∧ 1 ≤ n.R
/-- **The bound over the ideal check, at the caps.** With `Q` oracle calls in all and at most nine hidden parties, it is
`9.2 Qa/2¹⁶⁹ + 2⁻²¹⁴ + 3 Q²/2⁵¹³ + 46 Q/2²⁵⁶ + 2^0.43 R y`, where `y` is the key-only term with the remainder of the sampler and collisions, or `2⁻¹⁹²` if that is larger. The
first term is under `2⁻⁹³` at the cap, and the factor shows only where `y` passes the terms before it. -/
def Reading : Prop := ∀ (n : Numbers) (m : ℕ) (x : ℝ), n.AtCaps → m ≤ 9 → 0 ≤ x → 0 ≤ n.spill →
  n.bound m x ≤ 9.2 * n.Qa / 2 ^ 169 + 2⁻¹ ^ 214 + 3 * n.calls ^ 2 / 2 ^ 513 + 46 * n.calls / 2 ^ 256 +
    2 ^ (0.43 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (n.calls + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **The parts joined**, over the ideal check and for the printed rotation. By `SpecFigured` and `ExactCovers` the exact heavy draw meets the
premise on the sampler (`SpecCovered`). -/
def AtSpec : Prop := ∀ (Γ : Setting) (n : Numbers) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) j A, Γ.ρ ∈ rows → Γ.R = .spec →
  Γ.Δ.Sound n.R → CoversUpTo n.Z n.spill Γ.heavy → n.AtCaps → C ⊆ U.1 → Counted n A →
  advantage n C A ≤ 9.2 * n.Qa / 2 ^ 169 + 2⁻¹ ^ 214 + 3 * n.calls ^ 2 / 2 ^ 513 + 46 * n.calls / 2 ^ 256 + 2 ^ (0.43 : ℝ) * n.R *
    max (2⁻¹ ^ 192) (JointTest.keyOnly (shownDeal U) (forger n C U j A) + n.Qa * n.spill + (n.calls + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- **The exact heavy draw serves at the figure for `Z`**, with no remainder. -/
def SpecCovered : Prop := ∀ ρ ∈ rows, CoversUpTo (1 + 0.243 / 2 ^ 72) 0 (exactly ρ .spec)

end Glaze.Game
