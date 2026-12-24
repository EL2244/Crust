import Common.Smoothing.Proof.Compute
/-! # The certificate of smoothing for up to 50 makers -/
namespace HelpedWhiteout.Rows
theorem certFew : Common.Smoothing.certified (2 * (2796 : ℚ) ^ 2) (2 * (1785 : ℚ) ^ 2) 440 = true := by decide +kernel
end HelpedWhiteout.Rows
