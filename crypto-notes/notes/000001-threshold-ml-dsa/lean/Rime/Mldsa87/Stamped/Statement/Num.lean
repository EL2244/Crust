import Rime.Mldsa87.Proof.BoxSpec
import Rime.Mldsa87.Proof.Figures.AnyLength
import Rime.Mldsa87.Proof.Stamped.Layer
/-! # The stamped form: the bound on the box, with numbers for its figures

For at most 2^64 sessions and 2^68 commitments under a key. The rate passRate, the advantages, the gains and the three
terms of the opening sampler stay as they are. -/
open Common
noncomputable section
namespace Rime.Mldsa87.Num
open Finset Shared.Games Rime.Mldsa87.Stamped
/-- A claim for each row of the table, at each cap on messages, and each world within the two caps. -/
def Each (P : (e : Sheet) → World e.row.n → Prop) : Prop := ∀ e, Listed e → ∀ W, W.qS ≤ 2 ^ 64 → W.qC ≤ 2 ^ 68 → P e W
/-- The factors on images, on sums, of the step to the gadget and of masks at the order 2^18 lie near 1. -/
def Near : Prop := Each fun e W => Box.spread e.row W ≤ 1 + 1 / 2 ^ 300 ∧ Box.peel e.row W ≤ 1 + 1 / 2 ^ 40 ∧
  Real.exp (Lemmas.OneRound.Tok.kap e.row W.qC) ≤ 1.002 ∧ Real.exp (1792 * Share.drawn e.row W * 2 ^ 18 / 2 ^ 116) ≤ 1.001
/-- The bound on the ideal box, from the advantages k in MLWE and s in SelfTargetMSIS, a pair (x, y) of gains and a search
z. flip / 1000 bounds M/(M - 1) on the grid. -/
def ending (flip : ℕ) (k s x y z : ℝ) : ℝ :=
  (√(k + 1 / 2 ^ 3799 + (√(flip / 1000 * (√(s + y) + x) ^ 2 + y) + x) ^ 2 + y) + x) ^ 2 + z
/-- The bound on the box. P is passRate, draws / 10^5 bounds the loss of Sample, Λ/100 bounds the loss of ideal rejection
at the order a, Z bounds the ideal box, (x, y) is a pair of gains, and t holds the terms of the step to the gadget and
the cells not served. -/
def plain (P : ℝ) (draws Λ a : ℕ) (Z x y t : ℝ) : ℝ := 1 / P * (1 / 2 ^ 3799 + Real.exp (draws / 10 ^ 5) *
  (1.002 * ((√(1 / 2 ^ 290 + 1.001 * Real.exp (Λ / 100 / a) * Z ^ (1 - 1 / a : ℝ) + y) + x) ^ 2 + t)) ^ (1 - 1 / 16384 : ℝ))
/-- Two of the gains are not negative. -/
def Back (g : More) : Prop := ∀ k n μ, 0 ≤ μ → 0 ≤ g.backX k n μ ∧ 0 ≤ g.backE k n μ
/-- Box.bound is at most plain, at both orders of each row. -/
def Plain : Prop := Each fun e W => let ρ := e.row
  ∀ (C' : PieceSet (setting ρ W)) (Cn : Type) [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) w (r : Tokens.Rates) B (v : Gains) g N,
  O.Ok → 0 ≤ r.err → v.Plus → Back g → ∀ y ∈ e.loss[#W.C]?, ∀ p ∈ [(e.low, y.1), (e.high, y.2)],
  let n := (4 * ρ.K + 1) * (N + 2); let v₁ := v.under (max · 1) n; let g₁ := g.under (max · 1) n
  let v₂ := Box.gainsT (ρ := ρ) v N; let g₂ := Box.moreT (ρ := ρ) g N; let D := (Box.toIdeal C' O).run B
  Box.bound C' O w r p.1 B v g N ≤ plain (Box.passRate (setting ρ W)) e.draws p.2 p.1
    (ending e.flip (mlweAt ρ.dist.exact ((Ideal.toKey W.qC O).run D)) (selfTarget ((Ideal.toSis W.qC O).run D))
      (Ideal.xP O v₁ g₁ (N + 2) W.qC) (Ideal.eP O v₁ g₁ (N + 2) W.qC) (Ideal.shared ρ v₁ (N + 2)))
    (Tokens.xT O v₂ g₂ (N + 2)) (Tokens.eT O v₂ g₂ (N + 2))
    (W.qC * ρ.K * O.lost + Tokens.tok O w r ((Box.toTokens C').run B) v₂ g₂ (N + 2))
/-- The figures of the rows, Near and Plain. -/
def Claims : Prop := Numbers ∧ Near ∧ Plain
end Rime.Mldsa87.Num
