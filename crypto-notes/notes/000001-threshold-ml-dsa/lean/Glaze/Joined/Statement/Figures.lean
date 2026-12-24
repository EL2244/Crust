import Glaze.Joined.Statement.Session
/-! # The joined form: the figures of the bound

This file gives numbers for the probabilities in `Chances`, on the four rows and for each rotation that is near Haar, and it reads the bound of `Statement/Session` at the caps of the proof.

Two figures are weaker than those of proofs/glaze-joined.md. The mean lack is bounded by `0.3 · 2⁻⁷²`, where that file has 0.273: the proof here uses no
convexity of `δ`, and it bounds the roundings of the
matrix by their tails. A failed honest proof is bounded by `2⁻¹⁶³`, where that file has `2⁻¹⁶⁵`: one exponent serves all radii. So the factor at the caps is
`2^0.52`, where that file has under half a bit with
the samplers. A wrap has no split by the chain and stays under `2⁻¹⁹¹`. -/
noncomputable section
namespace Glaze.Game.Joined
open Common Finset

/-- **The derived numbers are those of the specification**: `m₀`, `b`, `C`, `N₁`, the start of the window and far on the rows 211 to 214, as Table 2 and the test vectors print them. -/
def Derived : Prop := ∀ L ∈ lines, (L.number, L.m₀, L.b, L.C, L.N₁, L.start, L.far) ∈ [(211, 38, 44069, 83658102130, 1092631, 1345545021921, 10624813256746),
  (212, 52, 45009, 81517151802, 1115937, 2578663868270, 11857932103095), (213, 60, 44862, 78308432686, 1112292, 3385871911925, 12665140146750),
  (214, 30, 44342, 32351038623, 1099399, 2043895974943, 11323164209768)]
/-- **The three figures** (lemmas W3, A2 (b) and (c), A11 (c) and A12 (b)), for each rotation that is near Haar. -/
def Figured : Prop := ∀ R : Rotation, R.NearHaar → ∀ L ∈ lines, Chances L R (1 + 0.3 / 2 ^ 72) (2⁻¹ ^ 191) (2⁻¹ ^ 163)
/-- **The three figures for the rotation of the specification.** -/
def SpecFigured : Prop := ∀ L ∈ lines, Chances L .spec (1 + 0.3 / 2 ^ 72) (2⁻¹ ^ 191) (2⁻¹ ^ 163)

/-- These figures, a rare set of chance at most `2⁻¹⁹¹`, the order 5,975 and `2²⁴ - 2` rounds of the loop, within the caps of the proof on attempts, answers and calls. -/
structure Numbers.AtCaps (n : Numbers) : Prop where
  figures : n.Z = 1 + 0.3 / 2 ^ 72 ∧ n.tail = 2⁻¹ ^ 191 ∧ n.fail = 2⁻¹ ^ 163 ∧ 0 ≤ n.rare ∧ n.rare ≤ 2⁻¹ ^ 191
  order : n.α = 5975 ∧ n.L = 2 ^ 24 - 2 ∧ 1 ≤ n.R ∧ 0 ≤ n.spill
  caps : n.Qa ≤ 2 ^ 72 ∧ n.Qs ≤ 2 ^ 64 ∧ n.calls ≤ 2 ^ 180
/-- **The bound at the caps.** It is at most the small terms plus `2^0.52 R` times the larger of `2⁻¹⁹²` and the advantage, for up to nine honest signers. -/
def Reading : Prop := ∀ n : Numbers, n.AtCaps → ∀ m ≤ 9, ∀ x, 0 ≤ x →
  n.bound m x ≤ 9.1 * n.Qa / 2 ^ 163 + 2⁻¹ ^ 215 + n.calls ^ 2 / 2 ^ 508 + 46 * n.calls / 2 ^ 256 +
    2 ^ (0.52 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (n.calls + 2 ^ 114) ^ 2 / 2 ^ 513)

end Glaze.Game.Joined
