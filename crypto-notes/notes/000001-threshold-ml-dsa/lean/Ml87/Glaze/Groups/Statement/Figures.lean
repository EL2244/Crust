import Ml87.Glaze.Groups.Statement.Session
-- A copy of `Ml87.Glaze.Joined.Statement.Figures` for keys on small groups.
/-! # The joined form: the figures of the bound

This file gives numbers for the probabilities in `Chances`, on the 19 rows and for each rotation that is near Haar, and it reads the bound of `Statement/Session` at the caps of the proof.

Two figures are weaker than those of proofs/glaze-groups.md. The mean lack is bounded by `0.305 · 2⁻⁷²`, where Table 3 has up to 0.260: the proof here uses no convexity of `δ`, and it bounds the roundings of the
matrix by their tails. A failed honest proof is bounded by `2⁻¹⁶¹`, where that file has `2^-165.1`: one exponent serves all radii. So the factor at the caps is
`2^0.52`, where that file has under 0.49 bit with the samplers.
A wrap has no split by the chain and stays under `2⁻¹⁹¹`. -/
noncomputable section
namespace Glaze.Game.Joined
open Common Finset

/-- **The derived numbers are the printed ones**: `m₀`, `b`, `N₁` and `C` as code/glaze/groups/vectors has them for the rows 140 to 149, and `m₀` and `b` as
Table 2 of proofs/glaze-finished-coins.md has them for the rows 151 and 153 and code/calc/variants/groups_tail_rows.py prints them for the rows 161 to 167. -/
def Derived : Prop := ∀ L ∈ lines, (L.number, L.m₀, L.b, L.N₁, L.C) ∈ [
  (140, 15, 43604, 1081102, 32753418874), (141, 26, 44761, 1109788, 35688597417), (142, 25, 43429, 1076763, 32614644763), (143, 23, 45130, 1118937, 31628616873),
  (144, 12, 43204, 1071184, 12961028057), (145, 11, 45168, 1119879, 11633614364), (146, 24, 44309, 1098581, 38314435951), (147, 22, 44087, 1093077, 34714967707),
  (148, 15, 42478, 1053184, 31964983809), (149, 33, 45058, 1117152, 44612314789)] ∨ (L.number, L.m₀, L.b) ∈ [
  (151, 14, 44657), (153, 13, 44308), (161, 44, 30349), (162, 41, 30422), (163, 39, 30367), (164, 37, 29486), (165, 45, 28407), (166, 41, 28651), (167, 39, 28575)]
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
