import TCB.Observer
namespace PQ.Code
open Isa.Core Isa.X86
-- sha256 a914a0f91dfc42e2d23f89d14eafe1410f96fcf6acd8b99aa05ca7b97784f9be
x86_program kem_avx512 "../../../code/asm/x86_64/kem_avx512.S" seen_by observer
end PQ.Code
