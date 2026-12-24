import Ml87.Glaze.Joined.Statement.Session
-- A copy of `Glaze.Joined.Statement.Figures` at the constants of ML-DSA-87.
/-! # The joined form: the figures of the bound

This file gives numbers for the probabilities in `Chances`, on the eleven rows and for each rotation that is near Haar, and it reads the bound of `Statement/Session` at the caps of the proof.

Two figures are weaker than those of proofs/glaze-joined.md. The mean lack is bounded by `0.305 · 2⁻⁷²`, where that file has 0.274: the proof here uses no
convexity of `δ`, and it bounds the roundings of the
matrix by their tails. A failed honest proof is bounded by `2⁻¹⁶¹`, where that file has `2⁻¹⁶⁵`: one exponent serves all radii. So the factor at the caps is
`2^0.52`, where that file has under half a bit on the rows 201 to 207, with the step to the grid and
the samplers. A wrap has no split by the chain and stays under `2⁻¹⁹¹`. -/
noncomputable section
namespace Glaze.Game.Joined
open Common Finset

/-- **The derived numbers are those of the specification**: `m₀`, `b`, `C`, `N₁`, the start of the window and far on the eleven rows, as Table 2 and the test vectors print them. -/
def Derived : Prop := ∀ L ∈ lines, (L.number, L.m₀, L.b, L.C, L.N₁, L.start, L.far) ∈ [
  (201, 19, 44389, 42463669689, 1100565, 678720985858, 9957989220683), (202, 27, 43682, 41850554105, 1083036, 1306285087594, 10585553322419),
  (203, 30, 45008, 40652742783, 1115912, 1714945313085, 10994213547910), (204, 14, 42776, 17729690909, 1060573, 805423501185, 10084691736010),
  (205, 15, 44415, 16305676229, 1101209, 1030870699818, 10310138934643), (206, 21, 43334, 27812837861, 1074407, 1156978367655, 10436246602480),
  (207, 13, 43930, 34461314934, 1089184, 384866325899, 9664134560724), (221, 23, 43252, 30091578745, 1072374, 1265835458288, 10545103693113),
  (222, 20, 43068, 30853778795, 1067812, 955325068614, 10234593303439), (223, 14, 44462, 31442946468, 1102375, 500861586409, 9780129821234),
  (225, 11, 42181, 11662103247, 1045820, 720955157634, 10000223392459)]
/-- **The three figures** (lemmas W3, A2 (b) and (c), A11 (c) and A12 (b)), for each rotation that is near Haar. -/
def Figured : Prop := ∀ R : Rotation, R.NearHaar → ∀ L ∈ lines, Chances L R (1 + 0.305 / 2 ^ 72) (2⁻¹ ^ 191) (2⁻¹ ^ 161)
/-- **The three figures for the rotation of the specification.** -/
def SpecFigured : Prop := ∀ L ∈ lines, Chances L .spec (1 + 0.305 / 2 ^ 72) (2⁻¹ ^ 191) (2⁻¹ ^ 161)

/-- These figures, a rare set of chance at most `2⁻¹⁹¹`, the order 5,975 and `2²⁴ - 2` rounds of the loop, within the caps of the proof on attempts, answers and calls. -/
structure Numbers.AtCaps (n : Numbers) : Prop where
  figures : n.Z = 1 + 0.305 / 2 ^ 72 ∧ n.tail = 2⁻¹ ^ 191 ∧ n.fail = 2⁻¹ ^ 161 ∧ 0 ≤ n.rare ∧ n.rare ≤ 2⁻¹ ^ 191
  order : n.α = 5975 ∧ n.L = 2 ^ 24 - 2 ∧ 1 ≤ n.R ∧ 0 ≤ n.spill
  caps : n.Qa ≤ 2 ^ 72 ∧ n.Qs ≤ 2 ^ 64 ∧ n.calls ≤ 2 ^ 180
/-- **The bound at the caps.** It is at most the small terms plus `2^0.52 R` times the larger of `2⁻¹⁹²` and the advantage, for up to nine honest signers. -/
def Reading : Prop := ∀ n : Numbers, n.AtCaps → ∀ m ≤ 9, ∀ x, 0 ≤ x →
  n.bound m x ≤ 9.1 * n.Qa / 2 ^ 161 + 2⁻¹ ^ 215 + n.calls ^ 2 / 2 ^ 508 + 46 * n.calls / 2 ^ 256 +
    2 ^ (0.52 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (n.calls + 2 ^ 114) ^ 2 / 2 ^ 513)

end Glaze.Game.Joined
