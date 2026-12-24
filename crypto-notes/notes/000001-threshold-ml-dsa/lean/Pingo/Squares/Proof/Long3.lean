import Pingo.Squares.Proof.Table

/-! # The range below `2³⁴`: the roots from 96448 to 111295 -/
namespace Pingo.Squares.Bits
set_option Elab.async false

theorem long_96448 : Range 98 96448 97600 :=
  range_of (J := 65) (g := 6) (k := 1217) odds_sound evens_sound (by decide +kernel)
theorem long_97600 : Range 98 97600 98496 :=
  range_of (J := 81) (g := 6) (k := 977) odds_sound evens_sound (by decide +kernel)
theorem long_98496 : Range 98 98496 99584 :=
  range_of (J := 68) (g := 6) (k := 1156) odds_sound evens_sound (by decide +kernel)
theorem long_99584 : Range 98 99584 100608 :=
  range_of (J := 71) (g := 6) (k := 1095) odds_sound evens_sound (by decide +kernel)
theorem long_100608 : Range 98 100608 101696 :=
  range_of (J := 65) (g := 6) (k := 1153) odds_sound evens_sound (by decide +kernel)
theorem long_101696 : Range 98 101696 102656 :=
  range_of (J := 72) (g := 6) (k := 1032) odds_sound evens_sound (by decide +kernel)
theorem long_102656 : Range 98 102656 103616 :=
  range_of (J := 65) (g := 6) (k := 1025) odds_sound evens_sound (by decide +kernel)
theorem long_103616 : Range 98 103616 104512 :=
  range_of (J := 78) (g := 6) (k := 974) odds_sound evens_sound (by decide +kernel)
theorem long_104512 : Range 98 104512 105472 :=
  range_of (J := 71) (g := 6) (k := 1031) odds_sound evens_sound (by decide +kernel)
theorem long_105472 : Range 98 105472 106496 :=
  range_of (J := 68) (g := 6) (k := 1092) odds_sound evens_sound (by decide +kernel)
theorem long_106496 : Range 98 106496 107520 :=
  range_of (J := 67) (g := 6) (k := 1091) odds_sound evens_sound (by decide +kernel)
theorem long_107520 : Range 98 107520 108480 :=
  range_of (J := 70) (g := 6) (k := 1030) odds_sound evens_sound (by decide +kernel)
theorem long_108480 : Range 98 108480 109504 :=
  range_of (J := 65) (g := 6) (k := 1089) odds_sound evens_sound (by decide +kernel)
theorem long_109504 : Range 98 109504 110336 :=
  range_of (J := 76) (g := 6) (k := 908) odds_sound evens_sound (by decide +kernel)
theorem long_110336 : Range 98 110336 111296 :=
  range_of (J := 67) (g := 6) (k := 1027) odds_sound evens_sound (by decide +kernel)

theorem long3 : Range 98 96448 111296 :=
  long_96448.trans <|
  long_97600.trans <|
  long_98496.trans <|
  long_99584.trans <|
  long_100608.trans <|
  long_101696.trans <|
  long_102656.trans <|
  long_103616.trans <|
  long_104512.trans <|
  long_105472.trans <|
  long_106496.trans <|
  long_107520.trans <|
  long_108480.trans <|
  long_109504.trans <|
  long_110336

end Pingo.Squares.Bits
