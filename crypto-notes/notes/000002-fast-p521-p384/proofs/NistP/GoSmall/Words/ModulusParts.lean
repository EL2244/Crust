import NistP.GoSmall.Words.ModulusCheck
import NistP.GoSmall.Words.Kernel
import NistP.GoSmall.Check.Bits
/-! # The parts are those of the code -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Modulus
open Isa NistP.Word Isa.Word NistP.Cert.Inv

theorem group_ok : isFn table ((List.range 32).map (base + ·)) code.divsteps.id (groupFn (base + 31)) = true := by kernel_decide
theorem steps_ok : ((table.drop base).take 32 == some stepFn :: repeats 3 base (base + 1) 30) = true := by kernel_decide
theorem zero_ok : isFn table [] code.isZero.id zeroFn = true := by kernel_decide
theorem p384_ok : (qp384.ok table && clears p384.n code.exactX_p384m && clears p384.n code.modX_p384m && (code.exactX_p384m.outs.drop 18).take 2 == [.c 0, .c 0]) = true := by kernel_decide
theorem n384_ok : (qn384.ok table && clears n384.n code.exactX_n384m && clears n384.n code.modX_n384m && (code.exactX_n384m.outs.drop 18).take 2 == [.c 0, .c 0]) = true := by kernel_decide
theorem p521_ok : (qp521.ok table && clears p521.n code.exactX_p521m && clears p521.n code.modX_p521m && (code.exactX_p521m.outs.drop 18).take 2 == [.c 0, .c 0]) = true := by kernel_decide
theorem n521_ok : (qn521.ok table && clears n521.n code.exactX_n521m && clears n521.n code.modX_n521m && (code.exactX_n521m.outs.drop 18).take 2 == [.c 0, .c 0]) = true := by kernel_decide
theorem mul_n384_ok : isFn table [code.mulX_n384m.id] code.mul_n384m.id (mulFn code.mulX_n384m.id code.reduce_n384m.id) = true := by kernel_decide
theorem mul_n521_ok : isFn table [code.mulX_n521m.id] code.mul_n521m.id (mulFn code.mulX_n521m.id code.reduce_n521m.id) = true := by kernel_decide
theorem unveil_ok : isFn table [code.leave.id] code.setLimbs.id (unveilFn code.leave.id) = true := by kernel_decide
theorem halve_ok : isFn table [code.add.id, code.shift.id] code.halveBy.id (halveFn code.add.id code.shift.id) = true := by kernel_decide
def shifted (j i : Nat) : Bits.Form := if 64 * j + i + 1 < 576 then Bits.var (64 * j + i + 1) else Bits.const false
def spread (j i : Nat) : Bits.Form := if i < 60 then (Bits.var (60 * j + i)).xor (Bits.const (veil.getLsbD i)) else Bits.const (veil.getLsbD i)
theorem shift_ok : Bits.gives code.shift 9 shifted = true := by kernel_decide
theorem spread_ok : Bits.gives code.setWords 9 spread = true := by kernel_decide

end NistP.GoSmall.Words.Modulus
