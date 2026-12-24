import Common.Threshold.Proof.Rounds.RoastHang
/-! # A coordinator in the shape of ROAST meets the goal with no clock, and two others lose it -/
namespace Common.Threshold.Rounds.Roast
theorem roast_is_robust_with_no_clock : Robust := robust
theorem roast_is_robust_in_form : RobustInForm := robustInForm
theorem roast_counts : Counts := counts
theorem roast_serves : Serves := serves
theorem two_rounds_hang : TwoRoundsHang := twoRoundsHang
theorem patience_hangs : PatienceHangs := patienceHangs
end Common.Threshold.Rounds.Roast
