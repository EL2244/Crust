import Rust.Spec.Machine

/-! # The join of the claims on the Rust code to those on the machine code, without proof -/

open FrodoAsm FrodoAsm.Verus FrodoAsm.Verus.Kem

namespace FrodoRust.Challenge

/-- If each call of a routine is a run of its bytes, the routines meet their contracts. -/
def X86_CALLS : Prop := ∀ [Unspecified] [Outside], Calls X86.Step → Contracts

def ARM_CALLS : Prop := ∀ [Unspecified] [Outside], Calls Arm.Step → Contracts

end FrodoRust.Challenge
