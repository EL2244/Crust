import Rime.Estimates.Model.Rows
import Rime.Estimates.Proof.GridNum
import Rime.Estimates.Statement.Piece
namespace Rime.Estimates.Grid
def fineAt (m : ℕ) : PieceDist → List (ℕ × ℕ) → Bool | .gauss a b, l => fine m a b l | .uniform, l => l.isEmpty
theorem rows_fine : ∀ ρ ∈ rows, fineAt (2 ^ 14) ρ.dist ρ.family := by decide +kernel
theorem of_fineAt : ∀ {d l}, fineAt (2 ^ 14) d l → Piece.Sound d l ∧ Piece.factor d l ≤ 1 + 1 / 2 ^ 14 ∧ 0 ≤ Piece.factor d l
  | .gauss .., _, h => by
    have := of_fine (by norm_num) h
    rw [Nat.cast_pow, Nat.cast_ofNat] at this
    exact ⟨this.1, this.2, this.1.factor_nonneg⟩
  | .uniform, _, h => ⟨List.isEmpty_iff.1 h, by norm_num [Piece.factor], zero_le_one⟩
theorem rows_sound : ∀ ρ ∈ rows, Piece.Sound ρ.dist ρ.family ∧ Piece.factor ρ.dist ρ.family ≤ 1 + 1 / 2 ^ 14 := fun ρ h =>
  have := of_fineAt (rows_fine ρ h); ⟨this.1, this.2.1⟩
theorem rows_factor : ∀ ρ ∈ rows, 0 ≤ Piece.factor ρ.dist ρ.family := fun ρ h => (of_fineAt (rows_fine ρ h)).2.2
end Rime.Estimates.Grid
