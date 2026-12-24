-- Written by vectors.py. Do not edit.
import NistP.GoSmall.Words.Vamd64Main
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Vamd64
open Isa Trace

/-- STATUS: entry gives one out of 4, with the sign of the digit. -/
theorem entryPairs521_4 : ActsOn text job.entryPairs521_4.sum (Named 10 10 4) (Enters (Trace.pairs true) params521.p 10 80) :=
  enters checked job.entryPairs521_4.mem (g := code.entryPairs521_4) (f := code.entryPairs521_4_fault) (id := code.negatePairs521.id) (neg := code.negatePairs521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePairs521_eval

/-- STATUS: entry gives one out of 32, with the sign of the digit. -/
theorem entryPairs521_32 : ActsOn text job.entryPairs521_32.sum (Named 10 10 32) (Enters (Trace.pairs true) params521.p 10 640) :=
  enters checked job.entryPairs521_32.mem (g := code.entryPairs521_32) (f := code.entryPairs521_32_fault) (id := code.negatePairs521.id) (neg := code.negatePairs521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePairs521_eval

/-- STATUS: entry gives one out of 256, with the sign of the digit. -/
theorem entryPairs521_256 : ActsOn text job.entryPairs521_256.sum (Named 10 10 256) (Enters (Trace.pairs true) params521.p 10 5120) :=
  enters checked job.entryPairs521_256.mem (g := code.entryPairs521_256) (f := code.entryPairs521_256_fault) (id := code.negatePairs521.id) (neg := code.negatePairs521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePairs521_eval

/-- STATUS: entry gives one out of 512, with the sign of the digit. -/
theorem entryPairs521_512 : ActsOn text job.entryPairs521_512.sum (Named 10 10 512) (Enters (Trace.pairs true) params521.p 10 10240) :=
  enters checked job.entryPairs521_512.mem (g := code.entryPairs521_512) (f := code.entryPairs521_512_fault) (id := code.negatePairs521.id) (neg := code.negatePairs521) rfl rfl rfl rfl (by kernel_decide) (fun _ _ _ => rfl) (by decide) negatePairs521_eval

end NistP.GoSmall.Words.Vamd64
