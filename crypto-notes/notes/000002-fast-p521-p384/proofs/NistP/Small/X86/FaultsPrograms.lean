import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- A program that clears fewer elements, stores the wrong slot, does not clear, or reads an input after its first store. -/
#control program_faults : [edit Dumps.ifma384 4 (· - 4 * 256), edit Dumps.ifma384 2 (· - 10 * 2 ^ 32), edit Dumps.ifma384 1 (· - 256), late].all (!accepts machine "ifma384" ·) = true

end NistP.Small.X86
