import Rime.Mldsa87.Proof.Figures.Samp
import Rime.Mldsa87.Proof.Figures.Spec
import Rime.Mldsa87.Proof.StockGiven
import Rime.Mldsa87.Proof.StockVoid
import Rime.Proof.Figures.Stock
open Common
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Shared.Games Shared.GamesRime
open scoped ENNReal
theorem stock_given : PieceDist.uniform.given = PieceDist.uniform.exact := Stock.given_eq
theorem stock_void : ((unif Strings).map stockPiece) none ≤ .ofReal (2 ^ (-1300 : ℤ)) := stock_void'
theorem stock_moment : moment 16384 PieceDist.uniform.given PieceDist.uniform.exact ≤ 1 := stock_given ▸ Constants.moment_self _ _
instance : ∀ d, Decidable (FitsDist d)
  | .gauss a b => by unfold FitsDist Fits; infer_instance | .uniform => isTrue trivial
theorem piece_of {d : PieceDist} (h : FitsDist d) : (unif Strings).map d.draw none ≤ .ofReal void ∧
    moment 16384 d.given d.exact ≤ .ofReal (Real.exp (16383 * vector)) := by
  cases d with
  | gauss a b =>
    have := samp_moment h.1 h.2.1 ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans (Nat.mul_le_mul_right _ (by norm_num))⟩
    simp only [Nat.cast_ofNat] at this
    have z := samp_none (v₁ := (a, 256)) (v₂ := (b, 256)) h.1
    rw [show (PieceDist.gauss a b).given = sampLaw (a, 256) (b, 256) from rfl, PieceDist.draw, PieceDist.exact]
    exact ⟨z, this⟩
  | uniform =>
    exact ⟨stock_void.trans (ENNReal.ofReal_le_ofReal (zpow_le_zpow_right₀ one_le_two (by norm_num))),
      stock_moment.trans (ENNReal.one_le_ofReal.2 (Real.one_le_exp (mul_nonneg (by norm_num) (by unfold vector; positivity))))⟩
end Rime.Mldsa87.Constants
