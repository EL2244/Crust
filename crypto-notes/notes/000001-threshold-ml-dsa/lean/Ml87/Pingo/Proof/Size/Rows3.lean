import Ml87.Pingo.Proof.Base.Small.Program
/-! # The program accepts rows 22 to 28 -/
set_option maxRecDepth 100000
namespace Ml87.Pingo.Size
open _root_.Pingo.Room.Size

theorem row21 : check ⟨.ramp, 9, 13, 4, 7, 112500, 19250, 475, 119, 13, 287427, 440, 2656, 5632,
    3842912289793779185, 12914275277907077513, 52⟩ 27800 1923468 1 = true := by
  decide +kernel
theorem row22 : check ⟨.ramp, 13, 19, 6, 13, 107500, 20000, 382, 131, 13, 231152, 484, 2700, 5632,
    2485424981459198748, 12198307082896551591, 54⟩ 27800 1684142 2 = true := by
  decide +kernel
theorem row23 : check ⟨.ramp, 17, 25, 8, 17, 112500, 19750, 374, 147, 13, 226311, 543, 2759, 5632,
    2382410945013553795, 12136716642522567478, 56⟩ 27800 1665119 2 = true := by
  decide +kernel
theorem row24 : check ⟨.ramp, 7, 10, 3, 4, 102500, 19250, 435, 82, 11, 263222, 303, 2519, 5376,
    3222921425453297576, 12606323076037156945, 51⟩ 27800 1816424 1 = true := by
  decide +kernel
theorem row25 : check ⟨.ramp, 9, 13, 4, 7, 102500, 19250, 320, 80, 11, 193635, 296, 2512, 5376,
    1744106770625813826, 11720990711999885203, 52⟩ 27800 1543198 2 = true := by
  decide +kernel
theorem row26 : check ⟨.ramp, 13, 19, 6, 13, 105000, 19250, 246, 84, 12, 148857, 311, 2527, 5376,
    1030727522239478196, 11151295041876716306, 54⟩ 27800 1394464 2 = true := by
  decide +kernel
theorem row27 : check ⟨.ramp, 17, 25, 8, 17, 102500, 19250, 258, 101, 12, 156118, 374, 2590, 5376,
    1133734352935044389, 11243674341103218815, 56⟩ 27800 1417141 2 = true := by
  decide +kernel

end Ml87.Pingo.Size
