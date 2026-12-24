-- Written by vectors.py. Do not edit.
import NistP.GoSmall.Words.Vamd64Main
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Vamd64
open Isa Trace

/-- STATUS: entry gives one out of 4, with the sign of the digit. -/
theorem entryPairs384_4 : ActsOn text job.entryPairs384_4.sum (Named 8 10 4) (Enters (Trace.pairs false) params384.p 10 64) :=
  enters checked job.entryPairs384_4.mem (g := code.entryPairs384_4) (f := code.entryPairs384_4_fault) (id := code.negatePairs384.id) (neg := code.negatePairs384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePairs384_eval

/-- STATUS: entry gives one out of 32, with the sign of the digit. -/
theorem entryPairs384_32 : ActsOn text job.entryPairs384_32.sum (Named 8 10 32) (Enters (Trace.pairs false) params384.p 10 512) :=
  enters checked job.entryPairs384_32.mem (g := code.entryPairs384_32) (f := code.entryPairs384_32_fault) (id := code.negatePairs384.id) (neg := code.negatePairs384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePairs384_eval

/-- STATUS: entry gives one out of 256, with the sign of the digit. -/
theorem entryPairs384_256 : ActsOn text job.entryPairs384_256.sum (Named 8 10 256) (Enters (Trace.pairs false) params384.p 10 4096) :=
  enters checked job.entryPairs384_256.mem (g := code.entryPairs384_256) (f := code.entryPairs384_256_fault) (id := code.negatePairs384.id) (neg := code.negatePairs384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePairs384_eval

/-- STATUS: entry gives one out of 512, with the sign of the digit. -/
theorem entryPairs384_512 : ActsOn text job.entryPairs384_512.sum (Named 8 10 512) (Enters (Trace.pairs false) params384.p 10 8192) :=
  enters checked job.entryPairs384_512.mem (g := code.entryPairs384_512) (f := code.entryPairs384_512_fault) (id := code.negatePairs384.id) (neg := code.negatePairs384) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePairs384_eval

end NistP.GoSmall.Words.Vamd64
