import Model.SR.LaG
import Model.SR.Emit
import Model.SR.Advance
namespace E2E.SR

theorem writeK (K : RO.Kem1) : StWriteK K := writeK' K (emit_of K (advance_tri K))
theorem writeR (K : RO.Kem1) : StWriteR K := writeR' K (emit_of K (advance_tri K))
theorem ready (K : RO.Kem1) : StReady K := ready' K
theorem mark (K : RO.Kem1) : StMark K := mark' K

end E2E.SR
