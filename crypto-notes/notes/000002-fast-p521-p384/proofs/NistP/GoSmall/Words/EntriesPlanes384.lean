-- Written by vectors.py. Do not edit.
import NistP.GoSmall.Words.Vamd64Main
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Vamd64
open Isa Trace

/-- STATUS: entry gives one out of 8, with the sign of the digit. -/
theorem entryPlanes384_8 : ActsOn text job.entryPlanes384_8.sum (Named 8 11 8) (Enters (planes false) params384.p 11 128) :=
  enters checked job.entryPlanes384_8.mem (g := code.entryPlanes384_8) (f := code.entryPlanes384_8_fault) (id := code.negatePlanes384.id) (neg := code.negatePlanes384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePlanes384_eval

/-- STATUS: entry gives one out of 32, with the sign of the digit. -/
theorem entryPlanes384_32 : ActsOn text job.entryPlanes384_32.sum (Named 8 11 32) (Enters (planes false) params384.p 11 512) :=
  enters checked job.entryPlanes384_32.mem (g := code.entryPlanes384_32) (f := code.entryPlanes384_32_fault) (id := code.negatePlanes384.id) (neg := code.negatePlanes384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePlanes384_eval

/-- STATUS: entry gives one out of 256, with the sign of the digit. -/
theorem entryPlanes384_256 : ActsOn text job.entryPlanes384_256.sum (Named 8 11 256) (Enters (planes false) params384.p 11 4096) :=
  enters checked job.entryPlanes384_256.mem (g := code.entryPlanes384_256) (f := code.entryPlanes384_256_fault) (id := code.negatePlanes384.id) (neg := code.negatePlanes384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePlanes384_eval

/-- STATUS: entry gives one out of 512, with the sign of the digit. -/
theorem entryPlanes384_512 : ActsOn text job.entryPlanes384_512.sum (Named 8 11 512) (Enters (planes false) params384.p 11 8192) :=
  enters checked job.entryPlanes384_512.mem (g := code.entryPlanes384_512) (f := code.entryPlanes384_512_fault) (id := code.negatePlanes384.id) (neg := code.negatePlanes384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePlanes384_eval

end NistP.GoSmall.Words.Vamd64
