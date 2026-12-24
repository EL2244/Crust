import NistP.Small.X86.Machine
import NistP.Small.X86.InvertPair
/-! # The passes of two inversions at once in machine.S -/
namespace NistP.Small.X86.Inv52
open Isa NistP.Kernel Isa.Kernel
set_option exponentiation.threshold 400

found pass8 : Contract × Fn := pairPassFound machine ⟨true, false⟩
found pass4 : Contract × Fn := pairPassFound machine ⟨false, false⟩
found passShort : Contract × Fn := pairPassFound machine ⟨false, true⟩
theorem pairPass384 : ∀ wide, pairPassOk machine (.of params384 wide) (table384 false) (cond wide pass8 passShort)
  | false => show pairPassOk machine ⟨false, true⟩ (table384 false) passShort by kernel_decide
  | true => show pairPassOk machine ⟨true, false⟩ (table384 false) pass8 by kernel_decide
theorem pairPass521 : ∀ wide, pairPassOk machine (.of params521 wide) (table521 false) (cond wide pass8 pass4)
  | false => show pairPassOk machine ⟨false, false⟩ (table521 false) pass4 by kernel_decide
  | true => show pairPassOk machine ⟨true, false⟩ (table521 false) pass8 by kernel_decide

end NistP.Small.X86.Inv52
