import LowerBounds.Reject.AnyLaw.Covariance.Proof.Numbers
/-! # The lines at the cut 7.65, for 9, 13 and 17 signers -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Counts
open Finset
open LowerBounds.Reject.Gauss (level)
open LowerBounds.Reject.AnyLaw.Covariance (Checks AllGood good_of_checks)

theorem checks_nine_0 :
    Checks 7.65 0.49212 0.1418 0.0608326 1.05587 0 0.4675 0.0024589 0.22298 0.00020218 7.7269 0.9973 0.465238 0.627986 19 7 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_nine_1 :
    Checks 7.65 0.49212 0.1418 0.0608326 1 0.4675 0.65572 0.0012726 0.09537 0.00007940 7.7276 1.0016 0.455514 0.634122 19 16 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_nine_2 :
    Checks 7.65 0.49212 0.1418 0.0608326 1.00451 0.65571 0.74072 0.0014375 0.10537 0.00008976 7.7291 1.0008 0.455829 0.633923 19 14 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_nine_3 :
    Checks 7.65 0.49212 0.1418 0.0608326 1.02962 0.74071 1.02962 0.0019982 0.17669 0.00015437 7.7354 0.9979 0.459808 0.631405 19 9 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem allGood_nine : AllGood 7.65 0.49212 0.1418 0.0608326 := by
  rintro v₁ v₂ h1 h2 (h | h | h | h)
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_nine_0 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_nine_1 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_nine_2 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_nine_3 h1 h2 h.1 h.2.1 h.2.2

theorem checks_thirteen_0 :
    Checks 7.65 0.42436 0.15496 0.0731117 1.05587 0 0.4675 0.0029552 0.22298 0.00029203 7.7428 0.9934 0.557327 0.572738 19 7 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_thirteen_1 :
    Checks 7.65 0.42436 0.15496 0.0731117 1 0.4675 0.65572 0.0015294 0.09537 0.00011469 7.7241 1.0011 0.546066 0.579225 19 16 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_thirteen_2 :
    Checks 7.65 0.42436 0.15496 0.0731117 1.00451 0.65571 0.74072 0.0017277 0.10537 0.00012965 7.727 1 0.546391 0.579036 19 14 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_thirteen_3 :
    Checks 7.65 0.42436 0.15496 0.0731117 1.02962 0.74071 1.02962 0.0024015 0.17669 0.00022297 7.7424 0.9955 0.550867 0.57645 19 9 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem allGood_thirteen : AllGood 7.65 0.42436 0.15496 0.0731117 := by
  rintro v₁ v₂ h1 h2 (h | h | h | h)
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_thirteen_0 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_thirteen_1 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_thirteen_2 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_thirteen_3 h1 h2 h.1 h.2.1 h.2.2

theorem checks_seventeen_0 :
    Checks 7.65 0.37378 0.1629 0.0836065 1.05587 0 0.4675 0.0033794 0.22298 0.00038188 7.7453 0.9915 0.634653 0.53012 19 7 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_seventeen_1 :
    Checks 7.65 0.37378 0.1629 0.0836065 1 0.4675 0.65572 0.0017489 0.09537 0.00014998 7.711 1.002 0.622286 0.536717 19 16 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_seventeen_2 :
    Checks 7.65 0.37378 0.1629 0.0836065 1.00451 0.65571 0.74072 0.0019756 0.10537 0.00016954 7.7146 1.0007 0.622568 0.536565 19 14 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_seventeen_3 :
    Checks 7.65 0.37378 0.1629 0.0836065 1.02962 0.74071 1.02962 0.0027462 0.17669 0.00029157 7.738 0.9948 0.627401 0.533978 19 9 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem allGood_seventeen : AllGood 7.65 0.37378 0.1629 0.0836065 := by
  rintro v₁ v₂ h1 h2 (h | h | h | h)
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_seventeen_0 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_seventeen_1 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_seventeen_2 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_seventeen_3 h1 h2 h.1 h.2.1 h.2.2

end LowerBounds.Reject.AnyLaw.Shares.Counts
