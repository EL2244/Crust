import NistP.Small.Aeneas.Join.Fitting
import NistP.Small.Aeneas.Fields
set_option maxRecDepth 20000
set_option exponentiation.threshold 700
namespace NistP.Small.Aeneas.Join

theorem fit_ifma384 : ∀ s ∈ [0, 4, 5, 6, 10, 12, 13], fit P384 (2 ^ 384) (Lit.ifma384.chosen (choiceOf false s)) false := by decide +kernel
theorem fit_ifma128384 : ∀ s ∈ [0], fit P384 (2 ^ 384) (Lit.ifma128384.chosen (choiceOf false s)) false := by decide +kernel
theorem fit_mulx384 : ∀ s ∈ [0, 8], fit P384 (2 ^ 384) (Lit.mulx384.chosen (choiceOf false s)) false := by decide +kernel
theorem fit_avx2384 : ∀ s ∈ [0, 9, 11], fit P384 (2 ^ 384) (Lit.avx2384.chosen (choiceOf false s)) false := by decide +kernel
theorem fit_sve384 : ∀ s ∈ [0, 1, 2], fit P384 (2 ^ 384) (Lit.sve384.chosen (choiceOf false s)) false := by decide +kernel
theorem fit_neon384 : ∀ s ∈ [0, 3, 7, 14], fit P384 (2 ^ 384) (Lit.neon384.chosen (choiceOf false s)) false := by decide +kernel
theorem fit_words384 : ∀ s ∈ [0, 3, 7, 14], fit P384 (2 ^ 384) (Lit.words384.chosen (choiceOf false s)) false := by decide +kernel

end NistP.Small.Aeneas.Join
