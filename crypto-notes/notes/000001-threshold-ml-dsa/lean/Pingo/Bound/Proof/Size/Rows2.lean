import Pingo.Bound.Proof.Size.Program
/-! # The program accepts rows 9 to 12 -/
set_option maxRecDepth 100000
namespace Pingo.Bound.Size

theorem row8 : check ⟨.ramp, 13, 19, 6, 13, 117500, 21250, 495, 169, 14, 299529, 625, 2841, 5632,
    4173333595727311692, 13068245017507564135, 54⟩ 19449 2078981 = true := by
  decide +kernel
theorem row9 : check ⟨.ramp, 17, 25, 8, 17, 117500, 21750, 516, 202, 15, 312236, 747, 2963, 5888,
    4534937411740177557, 13229911971821180357, 56⟩ 19649 2057065 = true := by
  decide +kernel
theorem row10 : check ⟨.stock, 5, 5, 2, 3, 107500, 21750, 1060, 173, 14, 641416, 639, 2855, 5632,
    19137487786913449174, 17417960135900521499, 50⟩ 22449 5088444 = true := by
  decide +kernel
theorem row11 : check ⟨.family, 5, 5, 2, 3, 100000, 21250, 822, 134, 13, 497400, 495, 2711, 5632,
    11508451986699869231, 15585692244783046580, 50⟩ 24249 3641091 = true := by
  decide +kernel

end Pingo.Bound.Size
