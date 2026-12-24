import Proof.X86.Routines.FrodoAesSaAesniLaid
import Proof.X86.Routines.FrodoAesSaVex

/-!
# The routine `frodo_aes_sa_aesni`
-/

namespace FrodoAsm.X86

private theorem statements :
    aes_correct frodo_aes_sa_aesni_mc aes_sa_product (fun _ => True) ∧
      aes_safe frodo_aes_sa_aesni_mc :=
  aes_statements
    (f := sav_parts 4 frodo_aesni_shape frodo_aesni_head frodo_aesni_step _ _ _ _ _ _)
    frodo_aes_sa_aesni_mc_bridge frodo_aes_sa_aesni_ok fun _ m0 hc =>
    sav_form (.inr ⟨rfl, rfl⟩) vex_lists_aesni hc m0 (aesni_shaped hc)

theorem FRODO_AES_SA_AESNI_SUBROUTINE_CORRECT :
    aes_correct frodo_aes_sa_aesni_mc aes_sa_product fun _ => True := statements.1

theorem FRODO_AES_SA_AESNI_SUBROUTINE_SAFE : aes_safe frodo_aes_sa_aesni_mc := statements.2

end FrodoAsm.X86
