-- Written by vectors.py. Do not edit.
import NistP.GoSmall.Words.Varm64Main
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Varm64
open Isa Trace

/-- STATUS: entry gives one out of 4, with the sign of the digit. -/
theorem entryTrios384_4 : ActsOn text job.entryTrios384_4.sum (Named 8 9 4) (Enters trios384 params384.p 9 64) :=
  enters checked job.entryTrios384_4.mem (g := code.entryTrios384_4) (f := code.entryTrios384_4_fault) (id := code.negateTrios384.id) (neg := code.negateTrios384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negateTrios384_eval

/-- STATUS: entry gives one out of 32, with the sign of the digit. -/
theorem entryTrios384_32 : ActsOn text job.entryTrios384_32.sum (Named 8 9 32) (Enters trios384 params384.p 9 512) :=
  enters checked job.entryTrios384_32.mem (g := code.entryTrios384_32) (f := code.entryTrios384_32_fault) (id := code.negateTrios384.id) (neg := code.negateTrios384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negateTrios384_eval

/-- STATUS: entry gives one out of 128, with the sign of the digit. -/
theorem entryTrios384_128 : ActsOn text job.entryTrios384_128.sum (Named 8 9 128) (Enters trios384 params384.p 9 2048) :=
  enters checked job.entryTrios384_128.mem (g := code.entryTrios384_128) (f := code.entryTrios384_128_fault) (id := code.negateTrios384.id) (neg := code.negateTrios384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negateTrios384_eval

end NistP.GoSmall.Words.Varm64
