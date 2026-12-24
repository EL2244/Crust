import Refine.Pingo.Statement.Draws
/-! # The radius on the tables of the code -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (firstKept)
open _root_.Pingo.Squares (horner)
/-- The model's proposed and threshold, at the ends and the scale of a shell. -/
def proposedBy (lo hi word : ℤ) : ℤ := lo + (hi - lo) * word / 2 ^ 128
def thresholdBy (scale rad : ℤ) : ℤ :=
  let e := horner (List.ofFn fun k : Fin 29 => 2 ^ 120 / k.val.factorial) (5 * 2 ^ 117 + -rad ^ 2 / 2 ^ 114) 120
  (fun h => h ^ 2 / 2 ^ 120)^[8] (scale * rad / 2 ^ 116 * (e ^ 2 / 2 ^ 120) / 2 ^ 120)
/-- The radius of the first try of 16 and 15 bytes that is kept, on the tables of the code. -/
def radiusBy (l : ℕ) : Flow → ℕ → Option (ℤ × ℕ) := firstKept 31 fun b =>
  let rad := proposedBy (ints latent.STARTS.val)[l]! ((ints latent.STARTS.val)[l + 1]! - 1) (number (b.take 16))
  if number (b.drop 16) < thresholdBy (ints latent.SCALES.val)[l]! rad then some rad else none
/-- The tables of the radius are the model's roundings. -/
def Pinned : Prop := ∀ l < 16, (ints latent.STARTS.val)[l]! = Squares.lowEnd (Scores.reach 257) l ∧
  (ints latent.STARTS.val)[l + 1]! - 1 = Squares.highEnd (Scores.reach 257) l ∧ (ints latent.SCALES.val)[l]! = Scores.scaleOf l

theorem Pinned.radius (h : Pinned) {l : ℕ} (hl : l < 16) : radiusAt l = radiusBy l := by
  obtain ⟨h1, h2, h3⟩ := h l hl
  rw [radiusBy, h1, h2, h3]; rfl

end Refine.Pingo
