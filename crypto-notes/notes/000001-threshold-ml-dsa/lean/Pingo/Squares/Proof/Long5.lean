import Pingo.Squares.Proof.Table

/-! # The range below `2³⁴`: the roots from 123328 to 131071 -/
namespace Pingo.Squares.Bits
set_option Elab.async false

theorem long_123328 : Range 98 123328 124224 :=
  range_of (J := 66) (g := 6) (k := 962) odds_sound evens_sound (by decide +kernel)
theorem long_124224 : Range 98 124224 124928 :=
  range_of (J := 77) (g := 6) (k := 781) odds_sound evens_sound (by decide +kernel)
theorem long_124928 : Range 98 124928 125696 :=
  range_of (J := 75) (g := 6) (k := 843) odds_sound evens_sound (by decide +kernel)
theorem long_125696 : Range 98 125696 126528 :=
  range_of (J := 67) (g := 6) (k := 899) odds_sound evens_sound (by decide +kernel)
theorem long_126528 : Range 98 126528 127232 :=
  range_of (J := 75) (g := 6) (k := 779) odds_sound evens_sound (by decide +kernel)
theorem long_127232 : Range 98 127232 127936 :=
  range_of (J := 77) (g := 6) (k := 781) odds_sound evens_sound (by decide +kernel)
theorem long_127936 : Range 98 127936 128640 :=
  range_of (J := 76) (g := 6) (k := 780) odds_sound evens_sound (by decide +kernel)
theorem long_128640 : Range 98 128640 129472 :=
  range_of (J := 68) (g := 6) (k := 900) odds_sound evens_sound (by decide +kernel)
theorem long_129472 : Range 98 129472 130112 :=
  range_of (J := 79) (g := 6) (k := 719) odds_sound evens_sound (by decide +kernel)
theorem long_130112 : Range 98 130112 130944 :=
  range_of (J := 67) (g := 6) (k := 899) odds_sound evens_sound (by decide +kernel)
theorem long_130944 : Range 98 130944 131072 :=
  range_of (J := 63) (g := 6) (k := 191) odds_sound evens_sound (by decide +kernel)

theorem long5 : Range 98 123328 131072 :=
  long_123328.trans <|
  long_124224.trans <|
  long_124928.trans <|
  long_125696.trans <|
  long_126528.trans <|
  long_127232.trans <|
  long_127936.trans <|
  long_128640.trans <|
  long_129472.trans <|
  long_130112.trans <|
  long_130944

end Pingo.Squares.Bits
