import NistP.Small.Aeneas.Glue.Fine
/-! # The checks of the glue on the dumps, for each set -/
set_option exponentiation.threshold 600
namespace NistP.Small.Aeneas
open _root_.Aeneas _root_.Aeneas.Std WP fastp Result

theorem ifma384_all : ∀ s ∈ [0, 4, 5, 6, 10, 12, 13], allOk (Lit.ifma384.chosen (choiceOf false s)) 384 16 true := by decide +kernel
theorem ifma128384_all : ∀ s ∈ [0], allOk (Lit.ifma128384.chosen (choiceOf false s)) 384 16 false := by decide +kernel
theorem avx2384_all : ∀ s ∈ [0, 9, 11], allOk (Lit.avx2384.chosen (choiceOf false s)) 384 16 false := by decide +kernel
theorem mulx384_all : ∀ s ∈ [0, 8], allOk (Lit.mulx384.chosen (choiceOf false s)) 384 12 false := by decide +kernel
theorem sve384_all : ∀ s ∈ [0, 1, 2], allOk (Lit.sve384.chosen (choiceOf false s)) 384 16 false := by decide +kernel
theorem words384_all : ∀ s ∈ [0, 3, 7, 14], allOk (Lit.words384.chosen (choiceOf false s)) 384 12 false := by decide +kernel
theorem neon384_all : ∀ s ∈ [0, 3, 7, 14], allOk (Lit.neon384.chosen (choiceOf false s)) 384 16 false := by decide +kernel
theorem portable384_all : ∀ s ∈ [0], allOk (Lit.portable384.chosen (choiceOf false s)) 384 12 false := by decide +kernel
theorem ifma521_all : ∀ s ∈ [0, 4, 5, 6, 10, 12, 13], allOk (Lit.ifma521.chosen (choiceOf true s)) 521 22 true := by decide +kernel
theorem ifma128521_all : ∀ s ∈ [0], allOk (Lit.ifma128521.chosen (choiceOf true s)) 521 22 false := by decide +kernel
theorem avx2521_all : ∀ s ∈ [0, 9, 11], allOk (Lit.avx2521.chosen (choiceOf true s)) 521 18 false := by decide +kernel
theorem mulx521_all : ∀ s ∈ [0, 8], allOk (Lit.mulx521.chosen (choiceOf true s)) 521 18 false := by decide +kernel
theorem sve521_all : ∀ s ∈ [0, 1, 2], allOk (Lit.sve521.chosen (choiceOf true s)) 521 18 false := by decide +kernel
theorem neon521_all : ∀ s ∈ [0, 3, 7, 14], allOk (Lit.neon521.chosen (choiceOf true s)) 521 18 false := by decide +kernel
theorem portable521_all : ∀ s ∈ [0], allOk (Lit.portable521.chosen (choiceOf true s)) 521 18 false := by decide +kernel

theorem fine384 (cpu k) : Fine (kit384 cpu k) ∧ checked (kit384 cpu k).D := by
  cases k
  case Ifma384 => exact Fine.of (w := 0) (k := .Ifma384) rfl (ifma384_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit384]) rfl (show 384 / 521 = 0 by norm_num) (by decide) rfl
  case Narrow384 => exact Fine.of (w := 0) (k := .Narrow384) rfl (ifma128384_all _ (by simp [setOf])) (by simp [kit384]) rfl (show 384 / 521 = 0 by norm_num) (by decide) rfl
  case Avx2384 => exact Fine.of (w := 0) (k := .Avx2384) rfl (avx2384_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit384]) rfl (show 384 / 521 = 0 by norm_num) (by decide) rfl
  case Mulx384 => exact Fine.of (w := 0) (k := .Mulx384) rfl (mulx384_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit384]) rfl (show 384 / 521 = 0 by norm_num) (by decide) rfl
  case Sve384 => exact Fine.of (w := 0) (k := .Sve384) rfl (sve384_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit384]) rfl (show 384 / 521 = 0 by norm_num) (by decide) rfl
  case Words384 => exact Fine.of (w := 0) (k := .Words384) rfl (words384_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit384]) rfl (show 384 / 521 = 0 by norm_num) (by decide) rfl
  case Neon384 => exact Fine.of (w := 0) (k := .Neon384) rfl (neon384_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit384]) rfl (show 384 / 521 = 0 by norm_num) (by decide) rfl
  all_goals exact Fine.of (w := 0) (k := .P384) rfl (portable384_all _ (by simp [setOf])) (by simp [kit384]) rfl (show 384 / 521 = 0 by norm_num) (by decide) rfl
theorem fine521 (cpu k) : Fine (kit521 cpu k) ∧ checked (kit521 cpu k).D := by
  cases k
  case Ifma521 => exact Fine.of (w := 1) (k := .Ifma521) rfl (ifma521_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit521]) rfl (show 521 / 521 = 1 by norm_num) (by decide) rfl
  case Narrow521 => exact Fine.of (w := 1) (k := .Narrow521) rfl (ifma128521_all _ (by simp [setOf])) (by simp [kit521]) rfl (show 521 / 521 = 1 by norm_num) (by decide) rfl
  case Avx2521 => exact Fine.of (w := 1) (k := .Avx2521) rfl (avx2521_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit521]) rfl (show 521 / 521 = 1 by norm_num) (by decide) rfl
  case Mulx521 => exact Fine.of (w := 1) (k := .Mulx521) rfl (mulx521_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit521]) rfl (show 521 / 521 = 1 by norm_num) (by decide) rfl
  case Sve521 => exact Fine.of (w := 1) (k := .Sve521) rfl (sve521_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit521]) rfl (show 521 / 521 = 1 by norm_num) (by decide) rfl
  case Neon521 => exact Fine.of (w := 1) (k := .Neon521) rfl (neon521_all _ (by simp only [setOf]; split_ifs <;> simp)) (by simp [kit521]) rfl (show 521 / 521 = 1 by norm_num) (by decide) rfl
  all_goals exact Fine.of (w := 1) (k := .P521) rfl (portable521_all _ (by simp [setOf])) (by simp [kit521]) rfl (show 521 / 521 = 1 by norm_num) (by decide) rfl

end NistP.Small.Aeneas
