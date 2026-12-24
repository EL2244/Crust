import Ml87.Pingo.Proof.Base.Small.Program
/-! # The program accepts rows 8 to 14 -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace Ml87.Pingo.Size
open _root_.Pingo.Room.Size

theorem row7 : check ⟨.family, 17, 17, 8, 9, 110000, 21500, 971, 277, 17, 587561, 1024, 3240, 6144,
    16058732761196473754, 16732780799742513974, 56⟩ 27800 3765569 1 = true := by
  decide +kernel
theorem row8 : check ⟨.family, 17, 18, 8, 9, 110000, 21250, 877, 250, 16, 530681, 924, 3140, 5888,
    13100034095213543230, 16009115390018858454, 56⟩ 27800 3343292 1 = true := by
  decide +kernel
theorem row9 : check ⟨.family, 17, 25, 8, 9, 110000, 21500, 867, 248, 16, 524630, 916, 3132, 5888,
    12802995442583685009, 15932130520218615142, 56⟩ 27800 3300384 1 = true := by
  decide +kernel
theorem row10 : check ⟨.family, 17, 27, 8, 9, 110000, 21250, 877, 250, 16, 530681, 924, 3140, 5888,
    13100034095213543230, 16009115390018858454, 56⟩ 27800 3343292 1 = true := by
  decide +kernel
theorem row11 : check ⟨.ramp, 9, 13, 4, 9, 105000, 20500, 665, 188, 14, 402398, 695, 2911, 5888,
    7532115575223580120, 14377013249449595073, 52⟩ 27800 2516534 1 = true := by
  decide +kernel
theorem row12 : check ⟨.ramp, 13, 19, 6, 13, 105000, 21000, 685, 233, 16, 414500, 861, 3077, 5888,
    7991980546319353633, 14530982989050081695, 54⟩ 27800 2587093 1 = true := by
  decide +kernel
theorem row13 : check ⟨.ramp, 17, 25, 8, 17, 110000, 21500, 697, 272, 17, 421761, 1005, 3221, 6144,
    8274431879196818606, 14623362288276584205, 56⟩ 27800 2630171 1 = true := by
  decide +kernel

end Ml87.Pingo.Size
