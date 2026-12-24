import LowerBounds.Reject.AnyLaw.Covariance.Proof.Numbers
/-! # The lines at 9, 13 and 17 parties -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open Finset
open LowerBounds.Reject.Gauss (level)

theorem checks_nine_0 :
    Checks 7.9 0.48098 0.14437 0.0608326 1.05587 0 0.4675 0.0024589 0.22298 0.00020511 7.9827 0.9959 0.48004 0.618759 20 7 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_nine_1 :
    Checks 7.9 0.48098 0.14437 0.0608326 1 0.4675 0.65572 0.0012726 0.09537 0.00008019 7.9779 1.0009 0.470059 0.624966 19 16 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_nine_2 :
    Checks 7.9 0.48098 0.14437 0.0608326 1.00451 0.65571 0.74072 0.0014375 0.10537 0.00009076 7.9794 1.0001 0.470347 0.624786 19 14 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_nine_3 :
    Checks 7.9 0.48098 0.14437 0.0608326 1.02962 0.74071 1.02962 0.0019982 0.17669 0.00015631 7.9891 0.9968 0.474452 0.622226 19 9 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem allGood_nine : AllGood 7.9 0.48098 0.14437 0.0608326 := by
  rintro v₁ v₂ h1 h2 (h | h | h | h)
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_nine_0 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_nine_1 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_nine_2 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_nine_3 h1 h2 h.1 h.2.1 h.2.2

theorem checks_thirteen_0 :
    Checks 7.95 0.41038 0.15738 0.0731117 1.05587 0 0.4675 0.0029552 0.22298 0.00029714 8.0435 0.9926 0.577935 0.561056 20 7 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_thirteen_1 :
    Checks 7.95 0.41038 0.15738 0.0731117 1 0.4675 0.65572 0.0015294 0.09537 0.00011606 8.0169 1.0012 0.566408 0.567561 19 16 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_thirteen_2 :
    Checks 7.95 0.41038 0.15738 0.0731117 1.00451 0.65571 0.74072 0.0017277 0.10537 0.00013139 8.0206 1 0.566734 0.567376 19 14 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_thirteen_3 :
    Checks 7.95 0.41038 0.15738 0.0731117 1.02962 0.74071 1.02962 0.0024015 0.17669 0.00022634 8.0398 0.9951 0.571276 0.564805 19 9 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem allGood_thirteen : AllGood 7.95 0.41038 0.15738 0.0731117 := by
  rintro v₁ v₂ h1 h2 (h | h | h | h)
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_thirteen_0 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_thirteen_1 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_thirteen_2 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_thirteen_3 h1 h2 h.1 h.2.1 h.2.2

theorem checks_seventeen_0 :
    Checks 8 0.35729 0.16554 0.0836065 1.05587 0 0.4675 0.0033794 0.22298 0.0003897 8.1033 0.9897 0.662366 0.51563 22 7 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_seventeen_1 :
    Checks 8 0.35729 0.16554 0.0836065 1 0.4675 0.65572 0.0017489 0.09537 0.00015207 8.0577 1.0014 0.64971 0.522198 19 16 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_seventeen_2 :
    Checks 8 0.35729 0.16554 0.0836065 1.00451 0.65571 0.74072 0.0019756 0.10537 0.00017221 8.0622 1 0.649971 0.522061 19 14 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem checks_seventeen_3 :
    Checks 8 0.35729 0.16554 0.0836065 1.02962 0.74071 1.02962 0.0027462 0.17669 0.00029674 8.0915 0.9935 0.65489 0.5195 19 9 := by
  simp only [Checks, level, sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

theorem allGood_seventeen : AllGood 8 0.35729 0.16554 0.0836065 := by
  rintro v₁ v₂ h1 h2 (h | h | h | h)
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_seventeen_0 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_seventeen_1 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_seventeen_2 h1 h2 h.1 h.2.1 h.2.2
  · exact good_of_checks (by norm_num) (by norm_num) (by norm_num) checks_seventeen_3 h1 h2 h.1 h.2.1 h.2.2

end LowerBounds.Reject.AnyLaw.Covariance
