import Pingo.Squares.Proof.Table

/-! # The range below `2³⁴`: the roots from 111296 to 123327 -/
namespace Pingo.Squares.Bits
set_option Elab.async false

theorem long_111296 : Range 98 111296 112256 :=
  range_of (J := 66) (g := 6) (k := 1026) odds_sound evens_sound (by decide +kernel)
theorem long_112256 : Range 98 112256 113088 :=
  range_of (J := 77) (g := 6) (k := 909) odds_sound evens_sound (by decide +kernel)
theorem long_113088 : Range 98 113088 113792 :=
  range_of (J := 84) (g := 6) (k := 788) odds_sound evens_sound (by decide +kernel)
theorem long_113792 : Range 98 113792 114688 :=
  range_of (J := 72) (g := 6) (k := 968) odds_sound evens_sound (by decide +kernel)
theorem long_114688 : Range 98 114688 115520 :=
  range_of (J := 73) (g := 6) (k := 905) odds_sound evens_sound (by decide +kernel)
theorem long_115520 : Range 98 115520 116288 :=
  range_of (J := 78) (g := 6) (k := 846) odds_sound evens_sound (by decide +kernel)
theorem long_116288 : Range 98 116288 117120 :=
  range_of (J := 71) (g := 6) (k := 903) odds_sound evens_sound (by decide +kernel)
theorem long_117120 : Range 98 117120 117888 :=
  range_of (J := 75) (g := 6) (k := 843) odds_sound evens_sound (by decide +kernel)
theorem long_117888 : Range 98 117888 118656 :=
  range_of (J := 78) (g := 6) (k := 846) odds_sound evens_sound (by decide +kernel)
theorem long_118656 : Range 98 118656 119616 :=
  range_of (J := 65) (g := 6) (k := 1025) odds_sound evens_sound (by decide +kernel)
theorem long_119616 : Range 98 119616 120448 :=
  range_of (J := 70) (g := 6) (k := 902) odds_sound evens_sound (by decide +kernel)
theorem long_120448 : Range 98 120448 121216 :=
  range_of (J := 76) (g := 6) (k := 844) odds_sound evens_sound (by decide +kernel)
theorem long_121216 : Range 98 121216 121728 :=
  range_of (J := 98) (g := 6) (k := 610) odds_sound evens_sound (by decide +kernel)
theorem long_121728 : Range 98 121728 122560 :=
  range_of (J := 72) (g := 6) (k := 904) odds_sound evens_sound (by decide +kernel)
theorem long_122560 : Range 98 122560 123328 :=
  range_of (J := 76) (g := 6) (k := 844) odds_sound evens_sound (by decide +kernel)

theorem long4 : Range 98 111296 123328 :=
  long_111296.trans <|
  long_112256.trans <|
  long_113088.trans <|
  long_113792.trans <|
  long_114688.trans <|
  long_115520.trans <|
  long_116288.trans <|
  long_117120.trans <|
  long_117888.trans <|
  long_118656.trans <|
  long_119616.trans <|
  long_120448.trans <|
  long_121216.trans <|
  long_121728.trans <|
  long_122560

end Pingo.Squares.Bits
