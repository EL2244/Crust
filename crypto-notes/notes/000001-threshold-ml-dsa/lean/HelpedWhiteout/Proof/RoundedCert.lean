import Common.Smoothing.Proof.Compute
/-! # The certificate of smoothing for the row on rung 3 -/
namespace HelpedWhiteout.Rounded
theorem cert : Common.Smoothing.certified (2 * (7309 : ℚ) ^ 2) (2 * (1116 : ℚ) ^ 2) 440 = true := by decide +kernel
end HelpedWhiteout.Rounded
