-- Written by vectors.py. Do not edit.
import NistP.GoSmall.Words.Vamd64Main
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Vamd64
open Isa Trace

/-- STATUS: entry gives one out of 8, with the sign of the digit. -/
theorem entryPlanes521_8 : ActsOn text job.entryPlanes521_8.sum (Named 11 11 8) (Enters (planes true) params521.p 11 176) :=
  enters checked job.entryPlanes521_8.mem (g := code.entryPlanes521_8) (f := code.entryPlanes521_8_fault) (id := code.negatePlanes521.id) (neg := code.negatePlanes521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePlanes521_eval

/-- STATUS: entry gives one out of 32, with the sign of the digit. -/
theorem entryPlanes521_32 : ActsOn text job.entryPlanes521_32.sum (Named 11 11 32) (Enters (planes true) params521.p 11 704) :=
  enters checked job.entryPlanes521_32.mem (g := code.entryPlanes521_32) (f := code.entryPlanes521_32_fault) (id := code.negatePlanes521.id) (neg := code.negatePlanes521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePlanes521_eval

/-- STATUS: entry gives one out of 256, with the sign of the digit. -/
theorem entryPlanes521_256 : ActsOn text job.entryPlanes521_256.sum (Named 11 11 256) (Enters (planes true) params521.p 11 5632) :=
  enters checked job.entryPlanes521_256.mem (g := code.entryPlanes521_256) (f := code.entryPlanes521_256_fault) (id := code.negatePlanes521.id) (neg := code.negatePlanes521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePlanes521_eval

/-- STATUS: entry gives one out of 512, with the sign of the digit. -/
theorem entryPlanes521_512 : ActsOn text job.entryPlanes521_512.sum (Named 11 11 512) (Enters (planes true) params521.p 11 11264) :=
  enters checked job.entryPlanes521_512.mem (g := code.entryPlanes521_512) (f := code.entryPlanes521_512_fault) (id := code.negatePlanes521.id) (neg := code.negatePlanes521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePlanes521_eval

end NistP.GoSmall.Words.Vamd64
