import Common.Smoothing.Proof.Compute
/-! # The certificate of smoothing for more than 50 makers -/
namespace HelpedWhiteout.Rows
theorem certMany : Common.Smoothing.certified (2 * (3959 : ℚ) ^ 2) (2 * (1267 : ℚ) ^ 2) 440 = true := by decide +kernel
end HelpedWhiteout.Rows
