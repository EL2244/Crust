import NistP.Small.A64.Above
import NistP.Kernel.Written
/-! # Control: a store below the stack pointer is seen -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86

/-- stur q0, [sp, #-16] is refused, str q0, [sp, #-32]! is not. -/
#control below_refused : (belowSp { mn := .a (.vstr 16 0 (.off 32 (-16))), ops := [] } && !indexed { mn := .a (.vstr 16 0 (.off 32 (-16))), ops := [] } && !belowSp { mn := .a (.vstr 16 0 (.pre 32 (-32))), ops := [] }) = true

end NistP.Small.A64
