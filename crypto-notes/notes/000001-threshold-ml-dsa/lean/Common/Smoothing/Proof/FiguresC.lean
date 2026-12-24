import Common.Smoothing.Proof.Image
/-! # Certified widths -/
namespace Common.Smoothing

theorem mostly_2900_2900 : Mostly 2900 2900 200 240 := by
  exact_mod_cast mostly_of_certified (s1 := 2900) (s2 := 2900) (a := 200) (b := 240) (by norm_num) (by norm_num)
    (by decide +kernel)
theorem mostly_2000_4000 : Mostly 2000 4000 200 240 := by
  exact_mod_cast mostly_of_certified (s1 := 2000) (s2 := 4000) (a := 200) (b := 240) (by norm_num) (by norm_num)
    (by decide +kernel)
theorem mostly_1000_7000 : Mostly 1000 7000 200 240 := by
  exact_mod_cast mostly_of_certified (s1 := 1000) (s2 := 7000) (a := 200) (b := 240) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
