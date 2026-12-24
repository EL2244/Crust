import NistP.Small.Aeneas.Join.Fitting
import NistP.Small.Aeneas.Fields
set_option maxRecDepth 20000
set_option exponentiation.threshold 700
namespace NistP.Small.Aeneas.Join

theorem fit_ifma521 : ∀ s ∈ [0, 4, 5, 6, 10, 12, 13], fit P521 (2 ^ 576) (Lit.ifma521.chosen (choiceOf true s)) false := by decide +kernel
theorem fit_ifma128521 : ∀ s ∈ [0], fit P521 (2 ^ 576) (Lit.ifma128521.chosen (choiceOf true s)) false := by decide +kernel
theorem fit_mulx521 : ∀ s ∈ [0, 8], fit P521 (2 ^ 576) (Lit.mulx521.chosen (choiceOf true s)) true := by decide +kernel
theorem fit_avx2521 : ∀ s ∈ [0, 9, 11], fit P521 (2 ^ 576) (Lit.avx2521.chosen (choiceOf true s)) false := by decide +kernel
theorem fit_sve521 : ∀ s ∈ [0, 1, 2], fit P521 (2 ^ 576) (Lit.sve521.chosen (choiceOf true s)) false := by decide +kernel
theorem fit_neon521 : ∀ s ∈ [0, 3, 7, 14], fit P521 (2 ^ 576) (Lit.neon521.chosen (choiceOf true s)) false := by decide +kernel

end NistP.Small.Aeneas.Join
