import Pingo.Squares.Proof.Table

/-! # The range below `2³⁴`: the roots from 80256 to 96447 -/
namespace Pingo.Squares.Bits
set_option Elab.async false

theorem long_80256 : Range 98 80256 81408 :=
  range_of (J := 79) (g := 6) (k := 1231) odds_sound evens_sound (by decide +kernel)
theorem long_81408 : Range 98 81408 82496 :=
  range_of (J := 80) (g := 6) (k := 1168) odds_sound evens_sound (by decide +kernel)
theorem long_82496 : Range 98 82496 83456 :=
  range_of (J := 87) (g := 6) (k := 1047) odds_sound evens_sound (by decide +kernel)
theorem long_83456 : Range 98 83456 84544 :=
  range_of (J := 80) (g := 6) (k := 1168) odds_sound evens_sound (by decide +kernel)
theorem long_84544 : Range 98 84544 85824 :=
  range_of (J := 68) (g := 6) (k := 1348) odds_sound evens_sound (by decide +kernel)
theorem long_85824 : Range 98 85824 87104 :=
  range_of (J := 67) (g := 6) (k := 1347) odds_sound evens_sound (by decide +kernel)
theorem long_87104 : Range 98 87104 88000 :=
  range_of (J := 89) (g := 6) (k := 985) odds_sound evens_sound (by decide +kernel)
theorem long_88000 : Range 98 88000 89088 :=
  range_of (J := 74) (g := 6) (k := 1162) odds_sound evens_sound (by decide +kernel)
theorem long_89088 : Range 98 89088 90048 :=
  range_of (J := 84) (g := 6) (k := 1044) odds_sound evens_sound (by decide +kernel)
theorem long_90048 : Range 98 90048 91264 :=
  range_of (J := 66) (g := 6) (k := 1282) odds_sound evens_sound (by decide +kernel)
theorem long_91264 : Range 98 91264 92288 :=
  range_of (J := 76) (g := 6) (k := 1100) odds_sound evens_sound (by decide +kernel)
theorem long_92288 : Range 98 92288 93504 :=
  range_of (J := 67) (g := 6) (k := 1283) odds_sound evens_sound (by decide +kernel)
theorem long_93504 : Range 98 93504 94592 :=
  range_of (J := 71) (g := 6) (k := 1159) odds_sound evens_sound (by decide +kernel)
theorem long_94592 : Range 98 94592 95424 :=
  range_of (J := 89) (g := 6) (k := 921) odds_sound evens_sound (by decide +kernel)
theorem long_95424 : Range 98 95424 96448 :=
  range_of (J := 75) (g := 6) (k := 1099) odds_sound evens_sound (by decide +kernel)

theorem long2 : Range 98 80256 96448 :=
  long_80256.trans <|
  long_81408.trans <|
  long_82496.trans <|
  long_83456.trans <|
  long_84544.trans <|
  long_85824.trans <|
  long_87104.trans <|
  long_88000.trans <|
  long_89088.trans <|
  long_90048.trans <|
  long_91264.trans <|
  long_92288.trans <|
  long_93504.trans <|
  long_94592.trans <|
  long_95424

end Pingo.Squares.Bits
