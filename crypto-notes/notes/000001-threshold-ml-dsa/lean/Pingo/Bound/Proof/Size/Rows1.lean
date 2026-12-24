import Pingo.Bound.Proof.Size.Program
/-! # The program accepts rows 5 to 8 -/
set_option maxRecDepth 100000
namespace Pingo.Bound.Size

theorem row4 : check ⟨.ramp, 7, 10, 3, 4, 117500, 20750, 845, 160, 14, 511318, 591, 2807, 5632,
    12161510283153236263, 15762766351191869321, 51⟩ 19049 3587869 = true := by
  decide +kernel
theorem row5 : check ⟨.ramp, 7, 10, 3, 7, 115000, 20250, 460, 115, 12, 278350, 425, 2641, 5376,
    3604025039097932728, 12798791611872238885, 51⟩ 15549 2111715 = true := by
  decide +kernel
theorem row6 : check ⟨.ramp, 9, 13, 4, 7, 117500, 20750, 616, 154, 13, 372747, 569, 2785, 5632,
    6462992647779727454, 13999773392492560793, 52⟩ 22549 2350205 = true := by
  decide +kernel
theorem row7 : check ⟨.ramp, 9, 13, 4, 9, 117500, 20500, 475, 135, 13, 287427, 499, 2715, 5632,
    3842912289793779185, 12914275277907077513, 52⟩ 14649 2098267 = true := by
  decide +kernel

end Pingo.Bound.Size
