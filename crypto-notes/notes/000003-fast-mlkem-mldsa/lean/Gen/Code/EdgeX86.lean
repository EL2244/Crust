import TCB.Observer
namespace PQ.Code
open Isa.Core Isa.X86
-- sha256 8821a38ccb90525f573ee01494e2c5559811d87cc926f52334988c75b648ffab
x86_program edge_avx512 "../../../code/asm/x86_64/edge_avx512.S" seen_by observer
-- sha256 acd32b78514928e70d55540939b0b38a1d865918006ff71c7a69718ece7809ea
x86_program edge_x86 "../../../code/asm/x86_64/edge_x86.S" seen_by observer
end PQ.Code
