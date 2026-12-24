import Proof.X86.Routines.FrodoAesAsAesniLaid
import Proof.X86.Routines.FrodoAesAsVex

/-!
# `frodo_aes_as_aesni`: `_CORRECT` and `_SAFE`
-/

namespace FrodoAsm.X86

theorem as_aesni_statements :
    aes_correct frodo_aes_as_aesni_mc aes_as_product (fun _ => True) ∧
      aes_safe frodo_aes_as_aesni_mc :=
  aes_statements (f := ⟨4, 64, frodo_aesni_shape, frodo_aesni_head, frodo_aesni_step,
      frodo_leave_vex, .run frodo_vex_init, .seq (.run frodo_vex_as_call) (as2_prog _ _ _ _), 0⟩)
    frodo_aes_as_aesni_mc_bridge frodo_aes_as_aesni_ok fun _ m0 hc =>
    as_vex_form (.inr ⟨rfl, rfl⟩) vex_lists_aesni hc m0 (aesni_shaped hc)

theorem FRODO_AES_AS_AESNI_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_as_aesni_mc aes_as_product fun _ => True := as_aesni_statements.1

theorem FRODO_AES_AS_AESNI_SUBROUTINE_SAFE : aes_safe frodo_aes_as_aesni_mc :=
  as_aesni_statements.2

end FrodoAsm.X86
