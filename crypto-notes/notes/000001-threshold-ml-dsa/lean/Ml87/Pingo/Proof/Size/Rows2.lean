import Ml87.Pingo.Proof.Base.Small.Program
/-! # The program accepts rows 15 to 21 -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace Ml87.Pingo.Size
open _root_.Pingo.Room.Size

theorem row14 : check ⟨.ramp, 9, 13, 4, 9, 110000, 21000, 810, 229, 16, 490139, 846, 3062, 5888,
    11174905753145418070, 15493312945556544071, 52⟩ 27800 3063195 1 = true := by
  decide +kernel
theorem row15 : check ⟨.ramp, 13, 19, 6, 13, 112500, 21500, 834, 284, 17, 504661, 1049, 3265, 6144,
    11846903098343872035, 15678071544009549089, 54⟩ 27800 3161526 1 = true := by
  decide +kernel
theorem row16 : check ⟨.ramp, 17, 25, 8, 17, 112500, 22250, 841, 328, 18, 508897, 1212, 3428, 6400,
    12046617740092237250, 15731964769670403604, 56⟩ 27800 3190630 1 = true := by
  decide +kernel
theorem row17 : check ⟨.ramp, 9, 13, 4, 9, 110000, 21500, 961, 271, 17, 581510, 1001, 3217, 6144,
    15729674052750678173, 16655795929942270662, 52⟩ 27800 3719019 1 = true := by
  decide +kernel
theorem row18 : check ⟨.ramp, 13, 19, 6, 13, 112500, 22250, 979, 332, 18, 592402, 1227, 3443, 6400,
    16324443324644255445, 16794371240116498087, 54⟩ 27800 3803088 1 = true := by
  decide +kernel
theorem row19 : check ⟨.ramp, 17, 25, 8, 17, 112500, 22500, 1011, 393, 20, 611766, 1452, 3668, 6656,
    17409088038981191037, 17040733001612434541, 56⟩ 27800 3955646 1 = true := by
  decide +kernel
theorem row20 : check ⟨.ramp, 7, 10, 3, 4, 110000, 19750, 639, 121, 13, 386665, 447, 2663, 5632,
    6954646714650988167, 14176847498901383534, 51⟩ 27800 2427120 1 = true := by
  decide +kernel

end Ml87.Pingo.Size
