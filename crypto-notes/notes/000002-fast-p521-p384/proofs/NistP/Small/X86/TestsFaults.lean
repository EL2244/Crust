import NistP.Small.X86.Tests
import NistP.Kernel.Written
/-! # Control: a test of memory is seen -/
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

/-- the first test, given an operand in memory, is refused. -/
#control test_refused : (machine.code.find? (·.mn == .s .test)).any (fun i => !testsMemory i && testsMemory { i with ops := [.mem default, i.ops.head!] }) = true

end NistP.Small.X86
