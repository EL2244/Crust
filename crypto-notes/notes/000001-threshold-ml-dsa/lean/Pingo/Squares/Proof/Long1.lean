import Pingo.Squares.Proof.Table

/-! # The range below `2³⁴`: the roots from 57408 to 80255 -/
namespace Pingo.Squares.Bits
set_option Elab.async false

theorem long_57408 : Range 98 57408 59392 :=
  range_of (J := 66) (g := 6) (k := 2050) odds_sound evens_sound (by decide +kernel)
theorem long_59392 : Range 98 59392 61120 :=
  range_of (J := 72) (g := 6) (k := 1800) odds_sound evens_sound (by decide +kernel)
theorem long_61120 : Range 98 61120 62720 :=
  range_of (J := 75) (g := 6) (k := 1675) odds_sound evens_sound (by decide +kernel)
theorem long_62720 : Range 98 62720 64384 :=
  range_of (J := 71) (g := 6) (k := 1735) odds_sound evens_sound (by decide +kernel)
theorem long_64384 : Range 98 64384 65792 :=
  range_of (J := 81) (g := 6) (k := 1489) odds_sound evens_sound (by decide +kernel)
theorem long_65792 : Range 98 65792 67520 :=
  range_of (J := 65) (g := 6) (k := 1793) odds_sound evens_sound (by decide +kernel)
theorem long_67520 : Range 98 67520 69120 :=
  range_of (J := 68) (g := 6) (k := 1668) odds_sound evens_sound (by decide +kernel)
theorem long_69120 : Range 98 69120 70720 :=
  range_of (J := 67) (g := 6) (k := 1667) odds_sound evens_sound (by decide +kernel)
theorem long_70720 : Range 98 70720 72192 :=
  range_of (J := 70) (g := 6) (k := 1542) odds_sound evens_sound (by decide +kernel)
theorem long_72192 : Range 98 72192 73600 :=
  range_of (J := 69) (g := 6) (k := 1477) odds_sound evens_sound (by decide +kernel)
theorem long_73600 : Range 98 73600 74880 :=
  range_of (J := 79) (g := 6) (k := 1359) odds_sound evens_sound (by decide +kernel)
theorem long_74880 : Range 98 74880 76160 :=
  range_of (J := 77) (g := 6) (k := 1357) odds_sound evens_sound (by decide +kernel)
theorem long_76160 : Range 98 76160 77504 :=
  range_of (J := 73) (g := 6) (k := 1417) odds_sound evens_sound (by decide +kernel)
theorem long_77504 : Range 98 77504 78848 :=
  range_of (J := 72) (g := 6) (k := 1416) odds_sound evens_sound (by decide +kernel)
theorem long_78848 : Range 98 78848 80256 :=
  range_of (J := 67) (g := 6) (k := 1475) odds_sound evens_sound (by decide +kernel)

theorem long1 : Range 98 57408 80256 :=
  long_57408.trans <|
  long_59392.trans <|
  long_61120.trans <|
  long_62720.trans <|
  long_64384.trans <|
  long_65792.trans <|
  long_67520.trans <|
  long_69120.trans <|
  long_70720.trans <|
  long_72192.trans <|
  long_73600.trans <|
  long_74880.trans <|
  long_76160.trans <|
  long_77504.trans <|
  long_78848

end Pingo.Squares.Bits
