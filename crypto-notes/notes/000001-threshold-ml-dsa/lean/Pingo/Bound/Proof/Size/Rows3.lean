import Pingo.Bound.Proof.Size.Program
/-! # The program accepts rows 13 to 16 -/
set_option maxRecDepth 100000
namespace Pingo.Bound.Size

theorem row12 : check ⟨.family, 5, 7, 2, 3, 110000, 21500, 932, 152, 13, 563962, 562, 2778, 5632,
    14794661477695792825, 16432538535254670327, 50⟩ 21849 3586217 = true := by
  decide +kernel
theorem row13 : check ⟨.family, 5, 9, 2, 3, 110000, 21750, 1127, 184, 14, 681959, 680, 2896, 5632,
    21633255463749630618, 17933775303031783204, 50⟩ 20749 4865944 = true := by
  decide +kernel
theorem row14 : check ⟨.covering, 7, 10, 3, 7, 107500, 22250, 850, 212, 15, 514343, 783, 2999, 5888,
    12305832958001409320, 15801252424757517316, 51⟩ 19649 3576030 = true := by
  decide +kernel
theorem row15 : check ⟨.covering, 9, 13, 4, 9, 112500, 23250, 1015, 286, 17, 614186, 1057, 3273, 6144,
    17547092835400645384, 17071521860464952937, 52⟩ 26149 4179547 = true := by
  decide +kernel

end Pingo.Bound.Size
