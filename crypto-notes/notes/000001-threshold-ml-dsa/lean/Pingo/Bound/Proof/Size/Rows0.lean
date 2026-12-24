import Pingo.Bound.Proof.Size.Program
/-! # The program accepts rows 1 to 4 -/
set_option maxRecDepth 100000
namespace Pingo.Bound.Size

theorem row0 : check ⟨.ramp, 5, 5, 2, 3, 115000, 20250, 658, 107, 12, 398162, 396, 2612, 5376,
    7374370726287385786, 14323120023788740558, 50⟩ 24549 2912617 = true := by
  decide +kernel
theorem row1 : check ⟨.ramp, 5, 7, 2, 3, 115000, 20250, 696, 114, 12, 421156, 422, 2638, 5376,
    8250710194134210690, 14615665073563454606, 50⟩ 12749 2847719 = true := by
  decide +kernel
theorem row2 : check ⟨.ramp, 5, 7, 2, 5, 115000, 20250, 427, 90, 12, 258382, 333, 2549, 5376,
    3105488028661950010, 12544745358332120153, 50⟩ 13149 2138233 = true := by
  decide +kernel
theorem row3 : check ⟨.ramp, 5, 9, 2, 3, 115000, 20250, 716, 117, 12, 433258, 433, 2649, 5632,
    8731694441144026151, 14769634813163941229, 50⟩ 16249 2699521 = true := by
  decide +kernel

end Pingo.Bound.Size
