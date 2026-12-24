import Rime.Estimates.Proof.Figures.Top
import Rime.Estimates.Proof.GridTop
import Rime.Estimates.Proof.GridWit
import Rime.Estimates.Proof.ShownNoisePlace
/-! # Suites 7 and 11: the lemmas on lattices, cells and rows

None speaks of an adversary in a game. -/
open Common Rime.Constants Rime.Estimates.Figs
namespace Rime.Estimates
/-- At each row the step to the problem under the key is sound, with a factor of at most 1 + 2^-14, and the lemmas on the
grid hold at each row with Gaussian pieces. -/
def Grid.AtRows : Prop := ∀ ρ ∈ rows, (Piece.Sound ρ.dist ρ.family ∧ Piece.factor ρ.dist ρ.family ≤ 1 + 1 / 2 ^ 14) ∧
  ∀ a b, ρ.dist = .gauss a b → Grid.Posterior a b ρ.family ∧ Grid.Covers a b ρ.family (1 + 1 / 2 ^ 14) ∧
  Grid.Blinds a b ρ.family ∧ Grid.Reduces a b ρ.family (1 + 1 / 2 ^ 14)
/-- For each set of T - 1 parties, the family lists the variances of the estimates among the parties outside it. -/
def Family : Prop := ∀ (ρ : Row) (W : World ρ.n) (C' : PieceSet (Masked.setting ρ W)), 0 < ρ.t → ρ.t ≤ ρ.n →
  ∃ l : List (Fin ρ.n × Fin ρ.n), l.Nodup ∧ (∀ p, p ∈ l ↔ p.1 ∉ C'.1 ∧ p.2 ∉ C'.1 ∧ p.1 ≤ p.2 ∧ (ρ.noise p.1 p.2).isSome) ∧
    l.map (fun p => ρ.noise p.1 p.2) = ρ.family.map some
/-- A draw of a piece, a nonce or a noise fails with a chance of at most 2^-120. -/
def Voids : Prop := ∀ ρ ∈ rows, (unif Strings).map ρ.dist.draw none ≤ .ofReal void ∧
  ∀ v ∈ ((32 * ρ.V, 1), (ρ.V, 1)) :: ρ.family.map fun u => ((u.1, 1), (u.2, 1)),
  (unif Strings).map (gaussianSample v.1 v.2) none ≤ .ofReal void
theorem draw_none {d : PieceDist} (h : FitsDist d) : (unif Strings).map d.draw none ≤ .ofReal void := by
  cases d with
  | gauss a b => rw [show PieceDist.draw (.gauss a b) = gaussianSample (a, 256) (b, 256) from rfl]; exact samp_none h.1
  | uniform =>
    have v : (2 : ℝ) ^ (-340 : ℤ) ≤ void := by unfold void; exact zpow_le_zpow_right₀ one_le_two (by norm_num)
    rw [show PieceDist.draw .uniform = stockPiece from rfl]; exact stock_void.trans (ENNReal.ofReal_le_ofReal v)
theorem voids : Voids := fun ρ h => ⟨draw_none (Figs.rows_fit ρ h).piece, fun v hv => by
  have f := Figs.rows_fit ρ h
  simp only [List.mem_cons, List.mem_map] at hv
  obtain rfl | ⟨u, hu, rfl⟩ := hv
  exacts [samp_none f.nonce.1, samp_none (f.hints u hu).1]⟩
/-- The rows with stock pieces are those of suite 2 with T < N ≤ 5, and have no estimates. -/
def Stock : Prop := stockRows.map (·.toRow) = flagRows.filter (fun ρ => ρ.t < ρ.n) ∧ ∀ ρ ∈ stockRows, ∀ i j, ρ.noise i j = none
/-- Lemmas E1 and E2 of proofs/rime-variants.md on the grid, with the factor and the deviations at each row, and the lemmas on cells, samplers and
the figures of rejection. None speaks of an adversary in a game, and Lemma E4 of that file is not among them. -/
theorem lemmas : (Grid.Lemmas ∧ Piece.Lemmas) ∧ Grid.AtRows ∧ Grid.Priced ∧ Family ∧ Voids ∧ Figs.Cells ∧ Figs.CellSize ∧ Figs.Decodes ∧
    HoldsFlags ∧ Figs.Met ∧ Figs.Needed ∧ Stock :=
  ⟨⟨Grid.lemmas, Piece.lemmas⟩, fun ρ h => ⟨Grid.rows_sound ρ h, Grid.at_rows ρ h⟩, Grid.widths_priced,
    fun _ _ C' h h' => ⟨Shown.places C', Shown.nodup_places, fun _ => Shown.mem_places, Shown.family_places h h'⟩,
    voids, Figs.cells_hold, Figs.cellSize, Figs.decodes, holdsFlags, Figs.met, Figs.needed, rfl, by decide⟩
end Rime.Estimates
