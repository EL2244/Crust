import Model.TR.LaG
import Model.TR.Emit
import Model.TR.Advance
namespace E2E.TR
set_option linter.unusedSectionVars false

theorem writeK (K : RO.Kem1) [RO.Tb K] : StWriteK K := writeK' K (emit_of K (advance_tri K))
theorem writeR (K : RO.Kem1) [RO.Tb K] : StWriteR K := writeR' K (emit_of K (advance_tri K))
theorem ready (K : RO.Kem1) [RO.Tb K] : StReady K := ready' K
theorem mark (K : RO.Kem1) [RO.Tb K] : StMark K := mark' K

end E2E.TR
