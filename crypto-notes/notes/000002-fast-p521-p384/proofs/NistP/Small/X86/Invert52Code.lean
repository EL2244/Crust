import NistP.Small.X86.Machine
import NistP.Small.X86.Invert52
/-! # The pass of INVERT with IFMA in machine.S, in 256 bits and in 128 -/
namespace NistP.Small.X86.Inv52

open NistP.Kernel Isa.Kernel in
found passContract : Isa.Contract := passFound machine false
theorem pass384 : passOk machine false (table384 false) passContract := by kernel_decide
theorem pass521 : passOk machine false (table521 false) passContract := by kernel_decide

open NistP.Kernel Isa.Kernel in
found narrowContract : Isa.Contract := passFound machine true
theorem narrow384 : passOk machine true (table384 true) narrowContract := by kernel_decide
theorem narrow521 : passOk machine true (table521 true) narrowContract := by kernel_decide

end NistP.Small.X86.Inv52
