import Aggregate.Circuit.Proof.Slot.CountList
import Aggregate.Inner.Proof.Unpack.SpareData

open Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Decode.Spare

theorem row0_ok : (row0 m).all (andB z) = true := by decide +kernel
theorem glue_ok : glueAnds.all (andB z) = true := by decide +kernel
theorem sel_ok : selAnds.all (andB z) = true := by decide +kernel
theorem step1_ok : (step1 sLF).all (andB z) = true := by decide +kernel
theorem step2_ok : (step2 sLF).all (andB z) = true := by decide +kernel
theorem step3_ok : (step3 sLF).all (andB z) = true := by decide +kernel
theorem step4_ok : (Rounds.Circ.step4 sLF.proj).all (andB z) = true := by decide +kernel
theorem col_ok : eqW ((linCol sLF.proj).eval z &&& low 49) 0 = true := by decide +kernel
theorem sp_ok : eqW ((linSp sLF.proj).eval z &&& low 49) 0 = true := by decide +kernel
theorem sign_ok : eqW ((linSign sLF.proj).eval z &&& low 49) 0 = true := by decide +kernel
theorem dec_ok : decodeList.all (andB z) = true := by decide +kernel
theorem cnt_ok : countList.all (andB z) = true := by decide +kernel

end Aggregate.Iop.Decode.Spare
