import Common.Smoothing.Proof.Image
/-! # Certified widths -/
namespace Common.Smoothing

theorem mostly_5000_1830 : Mostly 5000 1830 200 240 := by
  exact_mod_cast mostly_of_certified (s1 := 5000) (s2 := 1830) (a := 200) (b := 240) (by norm_num) (by norm_num)
    (by decide +kernel)
theorem mostly_4000_2210 : Mostly 4000 2210 200 240 := by
  exact_mod_cast mostly_of_certified (s1 := 4000) (s2 := 2210) (a := 200) (b := 240) (by norm_num) (by norm_num)
    (by decide +kernel)

end Common.Smoothing
