import Complete.Weights
/-! A line below the binomial tail, and the chance that all attempts fail. -/
namespace MlDsa.Complete
set_option maxRecDepth 100000

def check : Nat → Bool := under (66605184828 / 2 ^ 36) top slope 65535 (2 ^ 32) 81 (1024 * w0) 2048
theorem check₁ : (List.range 1574).all check = true := by decide +kernel
theorem check₂ : (List.range' 1574 535).all check = true := by decide +kernel
theorem check₃ : (List.range' (1574 + 535) 535).all check = true := by decide +kernel
theorem check₄ : (List.range' (1574 + 535 + 535) 535).all check = true := by decide +kernel
theorem line : Line :=
  line_of e_range.1 e_range.2 (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (all_join (all_join (all_join check₁ check₂) check₃) check₄)
theorem margin : Margin := by unfold Margin; decide +kernel
end MlDsa.Complete
