import Gen.X86.FrodoAesSaAesni
import Proof.X86.Step
import Proof.X86.Routines.FrodoParts

/-!
# The program of `frodo_aes_sa_aesni`

The program of this routine, and its lists of instructions that are not in `FrodoParts.lean`.
Written by `tools/programs.py`.
-/

namespace FrodoAsm.X86

open Wide

/-- The code between the landing pad and the return. -/
def frodo_aes_sa_aesni_prog : prog :=
  .seq (.run frodo_aes_enter) <|
  .seq (.put 0 3) <|
  .seq (.put 1 5) <|
  .seq (.put 2 12) <|
  .seq (.put 3 13) <|
  .seq (.put 4 14) <|
  .seq (.put 5 15) <|
  .seq (.run frodo_aes_unpack) <|
  .seq (.run frodo_aesni_shape) <|
  .seq (.put 6 7) <|
  .seq (.put 7 10) <|
  .seq (.put 8 11) <|
  .seq (.put 9 3) <|
  .seq (.put 10 5) <|
  .seq (.put 11 1) <|
  .seq (.put 12 0) <|
  .seq (.put 13 9) <|
  .seq (.put 14 12) <|
  .seq (.put 15 6) <|
  .seq (.put 16 2) <|
  .seq (.put 17 14) <|
  .seq (.run frodo_aes_constants) <|
  .seq (.seq (.run frodo_aes_f_start) <|
    .seq (.loop 613 654 <|
      .run frodo_aes_f) <|
    .seq (.run frodo_aes_g_start) <|
    .loop 670 713 <|
      .run frodo_aes_g) <|
  .seq (.seq (.run frodo_vex_init) <|
    .loop 721 734 <|
      .run frodo_vex_zero) <|
  .seq (.loop 734 4095 <|
    .seq (.get 8 7 0) <|
    .seq (.get 0 16 0) <|
    .seq (.run frodo_aesni_head) <|
    .seq (.get 6 17 0) <|
    .seq (.get 9 9 0) <|
    .seq (.get 10 10 0) <|
    .seq (.run frodo_aes_count) <|
    .seq (.put 9 9) <|
    .seq (.run frodo_aes_scale4) <|
    .seq (.run frodo_aes_compare) <|
    .seq (.skip false 935 3487 <|
      .loop 935 3487 <|
        .seq (.seq (.run frodo_aesni_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_theta) <|
        .seq (.seq (.run frodo_aesni_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_rho0) <|
        .seq (.run frodo_ride_chi0) <|
        .seq (.run frodo_ride_rho1) <|
        .seq (.seq (.run frodo_aesni_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_chi1) <|
        .seq (.run frodo_ride_rho2) <|
        .seq (.seq (.run frodo_aesni_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_chi2) <|
        .seq (.run frodo_ride_rho3) <|
        .seq (.run frodo_ride_chi3) <|
        .seq (.seq (.run frodo_aesni_step) <|
          .run frodo_aes_index4) <|
        .seq (.run frodo_ride_rho4) <|
        .seq (.run frodo_ride_chi4) <|
        .seq (.run frodo_ride_end) <|
        .seq (.skip true 3006 3478 <|
          .seq (.get 13 11 0) <|
          .seq (.get 9 12 0) <|
          .seq (.run frodo_ride_copy) <|
          .seq (.skip true 3411 3467 <|
            .run frodo_ride_more) <|
          .seq (.run frodo_ride_next) <|
          .put 11 13) <|
        .run frodo_aes_compare) <|
    .seq (.put 17 6) <|
    .seq (.get 15 13 0) <|
    .seq (.loop 3507 3746 <|
      .seq (.seq (.run frodo_aesni_step) <|
        .run frodo_aes_index4) <|
      .run frodo_aes_compare) <|
    .seq (.get 8 7 0) <|
    .seq (.get 7 6 0) <|
    .seq (.get 6 15 0) <|
    .seq (.get 1 13 0) <|
    .seq (.seq (.run frodo_vex_sa_call) <|
      .seq (.run frodo_sa2_start) <|
        .loop 3828 4031 <|
          .seq (.run frodo_sa2_head) <|
          .seq (.loop 3901 4012 <|
            .run frodo_sa2_step) <|
          .run frodo_sa2_end) <|
    .seq (.get 8 7 0) <|
    .seq (.get 10 14 0) <|
    .seq (.get 11 8 0) <|
    .seq (.run frodo_aes_advance64) <|
    .seq (.put 7 8) <|
    .seq (.put 14 10) <|
    .run frodo_aes_last) <|
  .seq (.get 3 0 0) <|
  .seq (.get 5 1 0) <|
  .seq (.get 12 2 0) <|
  .seq (.get 13 3 0) <|
  .seq (.get 14 4 0) <|
  .seq (.get 15 5 0) <|
  .seq (.run frodo_aes_leave) <|
  .run frodo_leave_vex

/-- The code is the program, and the stack pointer and the arguments decide its addresses and
its jumps. -/
theorem frodo_aes_sa_aesni_ok :
    routine_ok frodo_aes_sa_aesni_tmc frodo_aes_sa_aesni_prog 4176 6 = true := by
  decide +kernel

end FrodoAsm.X86
