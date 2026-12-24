import Proof.Bridge.Stack
import Proof.Bridge.Arm.Routines

/-! # The stack pointer during a call of each aarch64 routine -/

namespace FrodoAsm.Arm

open Bridge Bridge.Arm

theorem FRODO_SAMPLE_SUBROUTINE_STACK : stack_held frodo_sample_mc 0 :=
  stack_held_of_passes fetches passes_frodo_sample (by decide +kernel)

theorem FRODO_PREP_DOT_SUBROUTINE_STACK : stack_held frodo_prep_dot_mc 0 :=
  stack_held_of_passes fetches passes_frodo_prep_dot (by decide +kernel)

theorem FRODO_PREP_MLA_SUBROUTINE_STACK : stack_held frodo_prep_mla_mc 0 :=
  stack_held_of_passes fetches passes_frodo_prep_mla (by decide +kernel)

theorem FRODO_SA_DOT_SUBROUTINE_STACK : stack_held frodo_sa_dot_mc 464 :=
  stack_held_of_passes fetches passes_frodo_sa_dot (by decide +kernel)

theorem FRODO_SA_MLA_SUBROUTINE_STACK : stack_held frodo_sa_mla_mc 464 :=
  stack_held_of_passes fetches passes_frodo_sa_mla (by decide +kernel)

theorem FRODO_AS_DOT_SUBROUTINE_STACK : stack_held frodo_as_dot_mc 464 :=
  stack_held_of_passes fetches passes_frodo_as_dot (by decide +kernel)

theorem FRODO_AS_MLA_SUBROUTINE_STACK : stack_held frodo_as_mla_mc 464 :=
  stack_held_of_passes fetches passes_frodo_as_mla (by decide +kernel)

theorem FRODO_ROWS_AS_DOT_SUBROUTINE_STACK : stack_held frodo_rows_as_dot_mc 64 :=
  stack_held_of_passes fetches passes_frodo_rows_as_dot (by decide +kernel)

theorem FRODO_ROWS_AS_MLA_SUBROUTINE_STACK : stack_held frodo_rows_as_mla_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_as_mla (by decide +kernel)

theorem FRODO_ROWS_SA_DOT_SUBROUTINE_STACK : stack_held frodo_rows_sa_dot_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_sa_dot (by decide +kernel)

theorem FRODO_ROWS_SA_MLA_SUBROUTINE_STACK : stack_held frodo_rows_sa_mla_mc 0 :=
  stack_held_of_passes fetches passes_frodo_rows_sa_mla (by decide +kernel)

theorem FRODO_SQUEEZE2_SUBROUTINE_STACK : stack_held frodo_squeeze2_mc 224 :=
  stack_held_of_passes fetches passes_frodo_squeeze2 (by decide +kernel)

theorem FRODO_SQUEEZE3_SUBROUTINE_STACK : stack_held frodo_squeeze3_mc 224 :=
  stack_held_of_passes fetches passes_frodo_squeeze3 (by decide +kernel)

theorem FRODO_SQUEEZE4_SUBROUTINE_STACK : stack_held frodo_squeeze4_mc 624 :=
  stack_held_of_passes fetches passes_frodo_squeeze4 (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_STACK : stack_held sha3_keccak_f1600_x1_scalar_mc 128 :=
  stack_held_of_passes fetches passes_sha3_keccak_f1600_x1_scalar (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_STACK : stack_held sha3_keccak_f1600_x1_sha3_mc 64 :=
  stack_held_of_passes fetches passes_sha3_keccak_f1600_x1_sha3 (by decide +kernel)

end FrodoAsm.Arm
