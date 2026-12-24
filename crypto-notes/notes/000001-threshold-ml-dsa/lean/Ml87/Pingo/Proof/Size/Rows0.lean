import Ml87.Pingo.Proof.Base.Small.Program
/-! # The program accepts rows 1 to 7 -/
set_option maxRecDepth 100000
namespace Ml87.Pingo.Size
open _root_.Pingo.Room.Size

theorem row0 : check ⟨.family, 5, 5, 2, 3, 102500, 19750, 659, 108, 12, 398767, 399, 2615, 5376,
    7396798199876433182, 14330817238501870157, 50⟩ 27800 2495666 1 = true := by
  decide +kernel
theorem row1 : check ⟨.family, 5, 7, 2, 3, 100000, 19750, 753, 123, 13, 455647, 455, 2671, 5632,
    9657448007339522210, 15054482648225525677, 50⟩ 27800 2838584 1 = true := by
  decide +kernel
theorem row2 : check ⟨.family, 5, 9, 2, 3, 102500, 20000, 837, 137, 13, 506477, 506, 2722, 5632,
    11932317602599409604, 15701175910817885208, 50⟩ 27800 3173980 1 = true := by
  decide +kernel
theorem row3 : check ⟨.covering, 7, 10, 3, 7, 107500, 20250, 651, 162, 14, 393926, 599, 2815, 5632,
    7218295226756841795, 14269226798127886044, 51⟩ 27800 2468061 1 = true := by
  decide +kernel
theorem row4 : check ⟨.covering, 9, 13, 4, 9, 105000, 20750, 758, 214, 15, 458673, 791, 3007, 5888,
    9786146212937343136, 15092981444460120994, 52⟩ 27800 2857786 1 = true := by
  decide +kernel
theorem row5 : check ⟨.family, 9, 9, 4, 5, 105000, 20250, 780, 165, 14, 471985, 610, 2826, 5632,
    10362433145780712272, 15262345613486866815, 52⟩ 27800 2943409 1 = true := by
  decide +kernel
theorem row6 : check ⟨.family, 13, 13, 6, 7, 110000, 21000, 902, 227, 16, 545809, 839, 3055, 5888,
    13857558910108540193, 16201583925853940393, 54⟩ 27800 3452262 1 = true := by
  decide +kernel

end Ml87.Pingo.Size
