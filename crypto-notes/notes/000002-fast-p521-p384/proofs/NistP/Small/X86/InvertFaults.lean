import NistP.Small.X86.Invert
import NistP.Small.Dump.Data
import Isa.Include
/-! # The check passes the code and refuses injected faults -/
namespace NistP.Small.X86.Invert
open Isa

def text := include_str "machine.S"
def dump := Dumps.mulx384
def passes (a b : String) : List Bool :=
  let p := Isa.Core.Program.ofText [text.replace a b]
  let k := passesFound p params384
  if p.code.isEmpty then [true] else passesOk p table384 params384 k :: (inverts dump).map fun w => invertOk p table384 params384 35 k (invertFound p k (dump.constants, w))

#control sound : (passes "#" "#").all id = true
/-- One group less, another shift in the last matrix, the test on f, a carry cut short, the hand-over from other bits, a secret inversion that may exit, a limb less, idle turns counted twice. -/
#control faults : [passes "leaq 7(%r13,%r13,8)" "leaq 3(%r13,%r13,8)", passes "shlq $20, %rax" "shlq $21, %rax", passes "vpsrldq $8, %xmm10" "vpsrldq $0, %xmm10",
    passes "vpsrlq $30, %xmm7" "vpsrlq $31, %xmm7", passes "shrq $27, %r11" "shrq $26, %r11", passes "  je Lu_invert_group\n" "", passes "shll $4, %r13d" "shll $3, %r13d", passes "addl $16, %r8d" "addl $32, %r8d"].all (·.contains false) = true

end NistP.Small.X86.Invert
