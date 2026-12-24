-- Written by vectors.py. Do not edit.
import NistP.GoSmall.Words.Varm64Main
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Varm64
open Isa Trace

/-- STATUS: entry gives one out of 4, with the sign of the digit. -/
theorem entryTrios521_4 : ActsOn text job.entryTrios521_4.sum (Named 9 9 4) (Enters trios521 params521.p 9 72) :=
  enters checked job.entryTrios521_4.mem (g := code.entryTrios521_4) (f := code.entryTrios521_4_fault) (id := code.negateTrios521.id) (neg := code.negateTrios521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negateTrios521_eval

/-- STATUS: entry gives one out of 32, with the sign of the digit. -/
theorem entryTrios521_32 : ActsOn text job.entryTrios521_32.sum (Named 9 9 32) (Enters trios521 params521.p 9 576) :=
  enters checked job.entryTrios521_32.mem (g := code.entryTrios521_32) (f := code.entryTrios521_32_fault) (id := code.negateTrios521.id) (neg := code.negateTrios521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negateTrios521_eval

/-- STATUS: entry gives one out of 128, with the sign of the digit. -/
theorem entryTrios521_128 : ActsOn text job.entryTrios521_128.sum (Named 9 9 128) (Enters trios521 params521.p 9 2304) :=
  enters checked job.entryTrios521_128.mem (g := code.entryTrios521_128) (f := code.entryTrios521_128_fault) (id := code.negateTrios521.id) (neg := code.negateTrios521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negateTrios521_eval

/-- STATUS: entry gives one out of 256, with the sign of the digit. -/
theorem entryTrios521_256 : ActsOn text job.entryTrios521_256.sum (Named 9 9 256) (Enters trios521 params521.p 9 4608) :=
  enters checked job.entryTrios521_256.mem (g := code.entryTrios521_256) (f := code.entryTrios521_256_fault) (id := code.negateTrios521.id) (neg := code.negateTrios521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negateTrios521_eval

end NistP.GoSmall.Words.Varm64
