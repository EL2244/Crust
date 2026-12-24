import TCB.Observer
/-! # The faulty routines -/
namespace PQ.Isolated.Routines
open Isa.Core Isa.X86

x86_program faulty "x86_64/faulty.S" seen_by PQ.observer
a64_program faulty64 "aarch64/faulty.S" seen_by PQ.observer

end PQ.Isolated.Routines
