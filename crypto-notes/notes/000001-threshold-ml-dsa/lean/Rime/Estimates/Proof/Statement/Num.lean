import Rime.Estimates.Proof.Box.Many
import Rime.Estimates.Proof.Figures.Spec
import Rime.Estimates.Proof.Statement.NumTable
/-! # Suites 7 and 11: the figures of the box of attempts as numbers

The numbers hold for at most 2^64 sessions under a key, 512 tries for an attempt, and the orders 1,024 and 4,096. -/
open Common Rime.Constants
noncomputable section
namespace Rime.Estimates.Num
open Finset Shared.Games Rime.Estimates.Rest.Core
/-- The factors of the simulator's loop, of smoothing and of the grid are near 1. -/
def Near1 (F : Rest.Core.Frame) (φ : Figures) (m : ℕ) : Prop :=
  loopFactor F φ ^ F.na ≤ 1 + 1 / 2 ^ 20 ∧ φ.e ^ (2 * F.na) ≤ 1 + 1 / 2 ^ 31 ∧ φ.e ^ (m * F.na) ≤ 1 + 1 / 2 ^ 31 ∧ φ.Fh ≤ 1 + 1 / 2 ^ 14
/-- The bound on the ideal box, from the advantage x under the key and the bound U at the end problem. flip/1000 bounds
M/(M - 1). -/
def ending (flip : ℕ) (x U : ℝ) (weak : Bool) : ℝ := (1 + 1 / 2 ^ 20) * ((1 + 1 / 2 ^ 14) *
  (x + 1 / 2 ^ 218 + if weak then U else (1 + 1 / 2 ^ 31) * (flip / 1000 * ((1 + 1 / 2 ^ 20) * U) + 1 / 2 ^ 307)))
/-- The bound on the box of attempts, where k/128,000 bounds the term of the samplers, Λ the term of rejection at the
order a, and m counts attempts. -/
def plain (k Λ a : ℕ) (X : ℝ) (v : Gains) (m : ℕ) : ℝ := let ε := ec * cell
  1 / 2 ^ 218 + Real.exp (k / 128000) * ((√(Real.exp (Λ / a) * X ^ (1 - 1 / a : ℝ) + v.freshE 1 (8 * m + 8) m ε)
    + v.freshX 1 (8 * m + 8) m ε) ^ 2) ^ (1 - 1 / 16384 : ℝ)
/-- The gain freshX is not negative. -/
def Fresh (v : Gains) (m : ℕ) : Prop := 0 ≤ v.freshX 1 (8 * m + 8) m (ec * cell)
/-- A claim at each row, with its entry of the table for the number of corrupt parties, at both orders. -/
def EachFlags (P : ∀ (ρ : Row) (_ : World ρ.n) (_ : Figures) (_top : ℝ) (_a _Λ _flip : ℕ), Prop) : Prop :=
  tableFlags.length = rows.length ∧ ∀ x ∈ rows.zip tableFlags, x.2.lam.length = x.1.t ∧ ∀ (W : World x.1.n) high, W.qS ≤ 2 ^ 64 →
    ∀ y ∈ x.2.lam[#W.C]?, P x.1 W (Figs.figFlags x.1 (order high))
      (fR (ofRow x.1) (order high) (ofRow x.1).bmax) (order high) (pick high y) x.2.flip
/-- The table bounds the figures. -/
def NumbersFlags : Prop := EachFlags fun ρ W φ top _ Λ flip => let F := Many.frame ρ W 512
  Many.lam ρ W φ (ec - 1) top ≤ Λ ∧
  Many.lamS ρ W φ ≤ (Many.most ρ W * ρ.K + 1 : ℕ) / 128000 ∧ F.least / (F.least - 1) ≤ flip / 1000 ∧ Near1 F φ (Many.most ρ W)
/-- The bound on the box with these numbers. -/
def PlainFlags : Prop := EachFlags fun ρ W φ top a Λ flip => let F := Many.frame ρ W 512
  ∀ (C' : PieceSet (Masked.setting ρ W)) v B weak, Fresh v F.na → let D := (Many.toIdeal C').run B
  Many.bound C' φ (ec - 1) top 512 v B weak ≤ plain (Many.most ρ W * ρ.K + 1) Λ a ((1 + 1 / 2 ^ 31) * ending flip
    (Piece.problem ρ.dist ρ.family ((toGrid F (.claim weak)).run D)) (unsetBound F φ v D) weak) v F.na
/-- The numbers, and the bound with them. -/
def Claims : Prop := NumbersFlags ∧ PlainFlags
end Rime.Estimates.Num
