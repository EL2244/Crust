import Common.Smoothing.Proof.Image
/-! # Certified widths -/
namespace Common.Smoothing

theorem mostly_11000_950 : Mostly 11000 950 200 240 := by
  exact_mod_cast mostly_of_certified (s1 := 11000) (s2 := 950) (a := 200) (b := 240) (by norm_num) (by norm_num)
    (by decide +kernel)
theorem mostly_7970_1240 : Mostly 7970 1240 200 240 := by
  exact_mod_cast mostly_of_certified (s1 := 7970) (s2 := 1240) (a := 200) (b := 240) (by norm_num) (by norm_num)
    (by decide +kernel)
theorem mostly_2900_2900' : Mostly 2900 2900 300 140 := by
  exact_mod_cast mostly_of_certified (s1 := 2900) (s2 := 2900) (a := 300) (b := 140) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
