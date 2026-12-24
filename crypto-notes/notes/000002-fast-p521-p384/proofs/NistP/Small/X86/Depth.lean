import NistP.Small.X86.Machine
import NistP.Small.Dump.All
import Isa.Kernel.Eval
import NistP.Kernel.Ours
/-! # How much of the stack the runs on secrets clear -/
namespace NistP.Small.X86
set_option maxRecDepth 100000

/-- STATUS: without routines, the depth in `Keeps` is 16,384 bytes for each program on secrets. -/
theorem depth_margin : ∀ x ∈ [("ifma384", Dumps.ifma384), ("ifma521", Dumps.ifma521), ("ifma128384", Dumps.ifma128384), ("ifma128521", Dumps.ifma128521), ("avx2384", Dumps.avx2384), ("avx2521", Dumps.avx2521),
    ("mulx384", Dumps.mulx384), ("mulx521", Dumps.mulx521)], ∀ i ∈ secrets, ∀ v ∈ pacesOf 2, ((x.2.paced v).run i).secret ∧ depth (call machine (field x.1) ((x.2.paced v).run i)).toRun = 16384 := by decide +kernel
end NistP.Small.X86
