import Proof.X86.Routines.FrodoAesSaVaesLaid
import Proof.X86.Routines.FrodoAesSaVex

/-!
# The routine `frodo_aes_sa_vaes`
-/

namespace FrodoAsm.X86

private theorem statements :
    aes_correct frodo_aes_sa_vaes_mc aes_sa_product (fun _ => True) ∧
      aes_safe frodo_aes_sa_vaes_mc :=
  aes_statements
    (f := sav_parts 5 frodo_vaes_shape frodo_vaes_head frodo_vaes_step _ _ _ _ _ _)
    frodo_aes_sa_vaes_mc_bridge frodo_aes_sa_vaes_ok fun _ m0 hc =>
    sav_form (.inl ⟨rfl, rfl⟩) vex_lists_vaes hc m0 (vaes_shaped hc)

theorem FRODO_AES_SA_VAES_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_sa_vaes_mc aes_sa_product fun _ => True := statements.1

theorem FRODO_AES_SA_VAES_SUBROUTINE_SAFE : aes_safe frodo_aes_sa_vaes_mc := statements.2

end FrodoAsm.X86
