import Proof.X86.Routines.FrodoAesAsVaesLaid
import Proof.X86.Routines.FrodoAesAsVex

/-!
# `frodo_aes_as_vaes`: `_CORRECT` and `_SAFE`
-/

namespace FrodoAsm.X86

theorem as_vaes_statements :
    aes_correct frodo_aes_as_vaes_mc aes_as_product (fun _ => True) ∧
      aes_safe frodo_aes_as_vaes_mc :=
  aes_statements (f := ⟨5, 64, frodo_vaes_shape, frodo_vaes_head, frodo_vaes_step, frodo_leave_vex,
      .run frodo_vex_init, .seq (.run frodo_vex_as_call) (as2_prog _ _ _ _), 0⟩)
    frodo_aes_as_vaes_mc_bridge frodo_aes_as_vaes_ok fun _ m0 hc =>
    as_vex_form (.inl ⟨rfl, rfl⟩) vex_lists_vaes hc m0 (vaes_shaped hc)

theorem FRODO_AES_AS_VAES_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_as_vaes_mc aes_as_product fun _ => True := as_vaes_statements.1

theorem FRODO_AES_AS_VAES_SUBROUTINE_SAFE : aes_safe frodo_aes_as_vaes_mc :=
  as_vaes_statements.2

end FrodoAsm.X86
