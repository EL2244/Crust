import Refine.Gauss.Proof.Shape
import Rime.Mldsa87.Model.Rows
/-! # At 7 and 8 polynomials a draw of the crate gauss is the model's -/
namespace Rime.Mldsa87.MaskedForm.Tie
namespace Gauss
open Aeneas Aeneas.Std Rust Refine.Gauss Rime.Lemmas.Sampler

/-- The 448 blocks that the model reads. -/
def strings (blocks : List Refine.Gauss.Block) : Strings := fun i => Rust.fixed 136 (blocks[i.val]!).val
theorem bit_strings (blocks : List Refine.Gauss.Block) : Strings.bit (strings blocks) = bit 7 blocks := by
  funext i p
  unfold Strings.bit bit
  split
  · rename_i h
    rw [decide_eq_true (by omega), Bool.true_and, show p / 1088 = p / 8 / 136 by omega]
    unfold strings fixed fix
    dsimp only
    rw [bytes_getD (by simp; omega), getElem!_pos _ (p / 8 % 136) (by simp; omega)]
  · rename_i h
    rw [decide_eq_false (by omega), Bool.false_and]
theorem value_lane (X : ℕ → Bool) (b1 b2 : Blk) (g : ℕ) : Samp.value X b1 b2 g =
    (lane 60 X (if g < 28 then b1 else b2) g (Samp.ladBit X b1.m.sum g), tied 60 X (if g < 28 then b1 else b2) g) := by
  have : Refine.Gauss.high 60 X g = Samp.hiOf X g := by unfold Refine.Gauss.high Samp.hiOf; congr 1; funext t; congr 1; omega
  unfold lane tied
  rw [this]; rfl
theorem agrees (v₁ v₂ blocks good one two) (h : Drawn v₁ v₂ 7 8 blocks good one two) :
    gaussianSample v₁ v₂ (strings blocks) = if good then some (Refine.Gauss.flat 7 one, Refine.Gauss.flat 8 two) else none := by
  unfold gaussianSample
  rw [bit_strings]
  have e : (Samp.sampleVec (bit 7 blocks) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).2 = !good := by
    rw [h.flag, Bool.not_not]
    simp only [Samp.sampleVec, Samp.ties, value_lane, fails]
  have v (p : ℕ) (hp : p < 3840) : (Samp.sampleVec (bit 7 blocks) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).1.getD p 0 =
      (Samp.value (bit 7 blocks (p % 256 % 64)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) (4 * (p / 256) + p % 256 / 64)).1 := by
    unfold Samp.sampleVec; rw [map_range_getD _ _ hp]
  generalize Samp.sampleVec (bit 7 blocks) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) = r at e v ⊢
  dsimp only
  rw [e]
  cases good
  · rfl
  refine congrArg some (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;> have := i.isLt <;> dsimp only [Refine.Gauss.flat]
  · rw [v _ (by omega), value_lane, h.one_eq _ (by omega) _ (by omega), Refine.Gauss.first, if_pos (by omega)]
    refine congrArg (lane 60 _ _ _) (funext fun r => ?_)
    rw [Samp.ladBit, if_pos (by omega)]
  · rw [v _ (by omega), value_lane, h.two_eq _ (by omega) _ (by omega), second, if_neg (by omega),
      show (1792 + i.val) % 256 = i.val % 256 by omega, show (1792 + i.val) / 256 = 7 + i.val / 256 by omega,
      show 4 * (7 + i.val / 256) + i.val % 256 / 64 = 4 * 7 + (4 * (i.val / 256) + i.val % 256 / 64) by omega]
    refine congrArg (lane 60 _ _ _) (funext fun r => ?_)
    rw [Samp.ladBit, if_neg (by omega)]
    refine congrArg (bit 7 blocks _) ?_
    omega
end Gauss
open Refine.Gauss Rime.Lemmas.Sampler
/-- The variances of a piece's shape. Rows of stock pieces make a shape at 1/4, which they do not read. -/
def pieceWidths : PieceDist → (ℕ × ℕ) × (ℕ × ℕ)
  | .gauss v₁ v₂ => ((v₁, 256), (v₂, 256)) | .uniform => ((64, 256), (64, 256))
/-- The shapes of nonces and pieces fit at all rows, and pieces are under 2^12. -/
theorem rows_fit : ∀ ρ ∈ rows, Fits (32 * ρ.V, 1) (ρ.V, 1) 7 8 ∧ Fits (pieceWidths ρ.dist).1 (pieceWidths ρ.dist).2 7 8 := by
  decide +kernel
theorem pieces_small : ∀ ρ ∈ rows, bound (pieceWidths ρ.dist).1.1 256 ≤ 2 ^ 12 ∧ bound (pieceWidths ρ.dist).2.1 256 ≤ 2 ^ 12 := by
  decide +kernel
end Rime.Mldsa87.MaskedForm.Tie
