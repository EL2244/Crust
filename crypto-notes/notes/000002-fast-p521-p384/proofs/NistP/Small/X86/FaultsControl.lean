import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86

#control control : (accepts machine "ifma384" Dumps.ifma384 && accepts machine "mulx384" Dumps.mulx384) = true

end NistP.Small.X86
