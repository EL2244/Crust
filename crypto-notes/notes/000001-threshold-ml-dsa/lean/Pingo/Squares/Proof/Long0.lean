import Pingo.Squares.Proof.Table

/-! # The range below `2³⁴`: the roots from 0 to 57407 -/
namespace Pingo.Squares.Bits
set_option Elab.async false

theorem long_0 : Range 98 0 8192 :=
  range_of (J := 51) (g := 0) (k := 8192) odds_sound evens_sound (by decide +kernel)
theorem long_8192 : Range 98 8192 17792 :=
  range_of (J := 61) (g := 6) (k := 9661) odds_sound evens_sound (by decide +kernel)
theorem long_17792 : Range 98 17792 23104 :=
  range_of (J := 72) (g := 6) (k := 5384) odds_sound evens_sound (by decide +kernel)
theorem long_23104 : Range 98 23104 27840 :=
  range_of (J := 65) (g := 6) (k := 4801) odds_sound evens_sound (by decide +kernel)
theorem long_27840 : Range 98 27840 32000 :=
  range_of (J := 63) (g := 6) (k := 4223) odds_sound evens_sound (by decide +kernel)
theorem long_32000 : Range 98 32000 35584 :=
  range_of (J := 64) (g := 6) (k := 3648) odds_sound evens_sound (by decide +kernel)
theorem long_35584 : Range 98 35584 38464 :=
  range_of (J := 73) (g := 6) (k := 2953) odds_sound evens_sound (by decide +kernel)
theorem long_38464 : Range 98 38464 41024 :=
  range_of (J := 75) (g := 6) (k := 2635) odds_sound evens_sound (by decide +kernel)
theorem long_41024 : Range 98 41024 43584 :=
  range_of (J := 71) (g := 6) (k := 2631) odds_sound evens_sound (by decide +kernel)
theorem long_43584 : Range 98 43584 46080 :=
  range_of (J := 69) (g := 6) (k := 2565) odds_sound evens_sound (by decide +kernel)
theorem long_46080 : Range 98 46080 48704 :=
  range_of (J := 62) (g := 6) (k := 2686) odds_sound evens_sound (by decide +kernel)
theorem long_48704 : Range 98 48704 51136 :=
  range_of (J := 64) (g := 6) (k := 2496) odds_sound evens_sound (by decide +kernel)
theorem long_51136 : Range 98 51136 53184 :=
  range_of (J := 72) (g := 6) (k := 2120) odds_sound evens_sound (by decide +kernel)
theorem long_53184 : Range 98 53184 55424 :=
  range_of (J := 63) (g := 6) (k := 2303) odds_sound evens_sound (by decide +kernel)
theorem long_55424 : Range 98 55424 57408 :=
  range_of (J := 69) (g := 6) (k := 2053) odds_sound evens_sound (by decide +kernel)

theorem long0 : Range 98 0 57408 :=
  long_0.trans <|
  long_8192.trans <|
  long_17792.trans <|
  long_23104.trans <|
  long_27840.trans <|
  long_32000.trans <|
  long_35584.trans <|
  long_38464.trans <|
  long_41024.trans <|
  long_43584.trans <|
  long_46080.trans <|
  long_48704.trans <|
  long_51136.trans <|
  long_53184.trans <|
  long_55424

end Pingo.Squares.Bits
