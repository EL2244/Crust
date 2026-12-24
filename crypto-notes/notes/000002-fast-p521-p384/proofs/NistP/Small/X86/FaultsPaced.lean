import NistP.Small.X86.Faults
namespace NistP.Small.X86
open Isa Isa.Core Isa.X86


#control paced : (accepts machine "ifma384" Dumps.ifma384 [0, 13] 10 && accepts machine "ifma384" Dumps.ifma384 [2] && accepts machine "ifma384" Dumps.ifma384 [2, 7] 10 && accepts machine "ifma384" Dumps.ifma384 [17] 2 && accepts machine "ifma384" Dumps.ifma384 [2] 1) = true

end NistP.Small.X86
