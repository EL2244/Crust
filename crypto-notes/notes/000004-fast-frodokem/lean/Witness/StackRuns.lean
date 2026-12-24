import Witness.ArmRuns
import Witness.StackClaims
import Witness.X86Runs

/-!
# A run for each stack claim

A call that meets the hypotheses of a `_SAFE` claim holds its frame.
-/

namespace FrodoAsm.Witness.Runs

open Caller Start StackClaims

/-- With some arguments, and from any state, a call returns and holds its frame. -/
def kept (p : Cpu) (ret : Nat) (mc : List (BitVec 8)) (k : Nat) : Prop :=
  ∃ args, ∀ ra s, Held p (page 1 + N (mc.length - ret)) ra stack (stack - N k)
    (start p mc [] [] args ra s)

/-- The code fits its page, and the regions start after it and end below `2 ^ 64`. -/
abbrev laid (p : Cpu) (mc : List (BitVec 8)) (args : List (BitVec 64)) (ws : List Region) : Prop :=
  fits mc ∧ args.length ≤ p.args.length ∧ ∀ r ∈ ws, 2 ^ 21 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 2 ^ 64

theorem kept_of {c p ret mc args rr ws k} (hc : known c p) (h : frame_held c ret mc k)
    (q : Start.quiet p mc args rr ws) (hm : laid p mc args ws) : kept p ret.length mc k := by
  refine ⟨args, fun ra s => ?_⟩
  obtain ⟨evs, hb, q⟩ := q ra
  refine held hc.serves h (start_called (hc.imp (·.2) (·.2)) hm.2.1 hm.1 (by decide) (by decide))
    ((q s).imp within_self fun _ _ e => e ▸ hb) fun r hr => outside (.inl ⟨?_, (hm.2.2 r hr).2⟩)
  have := (hm.2.2 r hr).1
  have := hm.1
  simp only [page, BitVec.toNat_ofNat]
  omega

namespace X86

open FrodoAsm.X86 X86Calls

def stack_kept := kept x86 1

theorem stack_kept_of {mc args rr ws k} (h : X86.stack_held mc k) (q : Start.quiet x86 mc args rr ws)
    (hm : laid x86 mc args ws) : stack_kept mc k :=
  kept_of (.inl ⟨rfl, rfl⟩) h q hm

local macro "counts" : tactic => `(tactic| (
  try simp only [sample_counts, aes_counts, rows_as_counts, rows_sa_counts, shake_rows_counts,
    sponge2_counts, Frodo.valid_n]
  all_goals decide +kernel))

theorem FRODO_SAMPLE_SUBROUTINE_STACK : stack_kept frodo_sample_mc 0 :=
  stack_kept_of Solution.X86.FRODO_SAMPLE_SUBROUTINE_STACK
    (FRODO_SAMPLE_SUBROUTINE_SAFE 65536 (by counts)) (by decide +kernel)

theorem FRODO_AES_AS_AESNI_SUBROUTINE_STACK : stack_kept frodo_aes_as_aesni_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_AS_AESNI_SUBROUTINE_STACK
    (FRODO_AES_AS_AESNI_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_AS_VAES_SUBROUTINE_STACK : stack_kept frodo_aes_as_vaes_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_AS_VAES_SUBROUTINE_STACK
    (FRODO_AES_AS_VAES_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_AS_VL_SUBROUTINE_STACK : stack_kept frodo_aes_as_vl_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_AS_VL_SUBROUTINE_STACK
    (FRODO_AES_AS_VL_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_AS_VNNI_SUBROUTINE_STACK : stack_kept frodo_aes_as_vnni_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_AS_VNNI_SUBROUTINE_STACK
    (FRODO_AES_AS_VNNI_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_AS_WINO_SUBROUTINE_STACK : stack_kept frodo_aes_as_wino_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_AS_WINO_SUBROUTINE_STACK
    (FRODO_AES_AS_WINO_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_SA_AESNI_SUBROUTINE_STACK : stack_kept frodo_aes_sa_aesni_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_SA_AESNI_SUBROUTINE_STACK
    (FRODO_AES_SA_AESNI_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_SA_VAES_SUBROUTINE_STACK : stack_kept frodo_aes_sa_vaes_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_SA_VAES_SUBROUTINE_STACK
    (FRODO_AES_SA_VAES_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_SA_VL_SUBROUTINE_STACK : stack_kept frodo_aes_sa_vl_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_SA_VL_SUBROUTINE_STACK
    (FRODO_AES_SA_VL_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_SA_VNNI_SUBROUTINE_STACK : stack_kept frodo_aes_sa_vnni_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_SA_VNNI_SUBROUTINE_STACK
    (FRODO_AES_SA_VNNI_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_AES_SA_WINO_SUBROUTINE_STACK : stack_kept frodo_aes_sa_wino_mc 144 :=
  stack_kept_of Solution.X86.FRODO_AES_SA_WINO_SUBROUTINE_STACK
    (FRODO_AES_SA_WINO_SUBROUTINE_SAFE 976 116 136 (by counts)) (by decide +kernel)

theorem FRODO_ROWS_AS_AVX2_SUBROUTINE_STACK : stack_kept frodo_rows_as_avx2_mc 0 :=
  stack_kept_of Solution.X86.FRODO_ROWS_AS_AVX2_SUBROUTINE_STACK
    (FRODO_ROWS_AS_AVX2_SUBROUTINE_SAFE 976 2112 8 (by counts)) (by decide +kernel)

theorem FRODO_ROWS_AS_VL_SUBROUTINE_STACK : stack_kept frodo_rows_as_vl_mc 0 :=
  stack_kept_of Solution.X86.FRODO_ROWS_AS_VL_SUBROUTINE_STACK
    (FRODO_ROWS_AS_VL_SUBROUTINE_SAFE 976 2112 8 (by counts)) (by decide +kernel)

theorem FRODO_ROWS_AS_VNNI_SUBROUTINE_STACK : stack_kept frodo_rows_as_vnni_mc 0 :=
  stack_kept_of Solution.X86.FRODO_ROWS_AS_VNNI_SUBROUTINE_STACK
    (FRODO_ROWS_AS_VNNI_SUBROUTINE_SAFE 976 2112 8 (by counts)) (by decide +kernel)

theorem FRODO_ROWS_SA_AVX2_SUBROUTINE_STACK : stack_kept frodo_rows_sa_avx2_mc 0 :=
  stack_kept_of Solution.X86.FRODO_ROWS_SA_AVX2_SUBROUTINE_STACK
    (FRODO_ROWS_SA_AVX2_SUBROUTINE_SAFE 968 976 2112 (by counts)) (by decide +kernel)

theorem FRODO_ROWS_SA_VL_SUBROUTINE_STACK : stack_kept frodo_rows_sa_vl_mc 0 :=
  stack_kept_of Solution.X86.FRODO_ROWS_SA_VL_SUBROUTINE_STACK
    (FRODO_ROWS_SA_VL_SUBROUTINE_SAFE 968 976 2112 (by counts)) (by decide +kernel)

theorem FRODO_ROWS_SA_VNNI_SUBROUTINE_STACK : stack_kept frodo_rows_sa_vnni_mc 0 :=
  stack_kept_of Solution.X86.FRODO_ROWS_SA_VNNI_SUBROUTINE_STACK
    (FRODO_ROWS_SA_VNNI_SUBROUTINE_SAFE 968 976 2112 (by counts)) (by decide +kernel)

theorem FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_STACK : stack_kept frodo_shake_rows4_avx2_mc 1696 :=
  stack_kept_of Solution.X86.FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_STACK
    (FRODO_SHAKE_ROWS4_AVX2_SUBROUTINE_SAFE 968 12 2112 (by counts)) (by decide +kernel)

theorem FRODO_SHAKE_ROWS4_VL_SUBROUTINE_STACK : stack_kept frodo_shake_rows4_vl_mc 0 :=
  stack_kept_of Solution.X86.FRODO_SHAKE_ROWS4_VL_SUBROUTINE_STACK
    (FRODO_SHAKE_ROWS4_VL_SUBROUTINE_SAFE 968 12 2112 (by counts)) (by decide +kernel)

theorem FRODO_SHAKE_ROWS8_SUBROUTINE_STACK : stack_kept frodo_shake_rows8_mc 0 :=
  stack_kept_of Solution.X86.FRODO_SHAKE_ROWS8_SUBROUTINE_STACK
    (FRODO_SHAKE_ROWS8_SUBROUTINE_SAFE 968 12 2112 (by counts)) (by decide +kernel)

theorem FRODO_SPONGE2_SUBROUTINE_STACK : stack_kept frodo_sponge2_mc 0 :=
  stack_kept_of Solution.X86.FRODO_SPONGE2_SUBROUTINE_STACK
    (FRODO_SPONGE2_SUBROUTINE_SAFE 1024 136 168 (by counts)) (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_STACK : stack_kept sha3_keccak_f1600_x1_avx512_mc 0 :=
  stack_kept_of Solution.X86.SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_STACK
    SHA3_KECCAK_F1600_X1_AVX512_SUBROUTINE_SAFE (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_STACK : stack_kept sha3_keccak_f1600_x1_scalar_mc 256 :=
  stack_kept_of Solution.X86.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_STACK
    SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE (by decide +kernel)

theorem SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_STACK : stack_kept sha3_keccak_f1600_x2_avx2_mc 832 :=
  stack_kept_of Solution.X86.SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_STACK
    SHA3_KECCAK_F1600_X2_AVX2_SUBROUTINE_SAFE (by decide +kernel)

end X86

namespace Arm

open FrodoAsm.Arm ArmCalls

def stack_kept := kept arm 4

theorem stack_kept_of {mc args rr ws k} (h : Arm.stack_held mc k) (q : Start.quiet arm mc args rr ws)
    (hm : laid arm mc args ws) : stack_kept mc k :=
  kept_of (.inr ⟨rfl, rfl⟩) h q hm

local macro "arm_counts" : tactic => `(tactic| (
  try simp only [sample_counts, as_tile_counts, sa_tile_counts, rows_as_counts,
    Spec.Arm.rows_sa_counts, squeeze_counts, Frodo.valid_n]
  all_goals decide +kernel))

theorem FRODO_SAMPLE_SUBROUTINE_STACK : stack_kept (entry frodo_sample_mc) 0 :=
  stack_kept_of Solution.Arm.FRODO_SAMPLE_SUBROUTINE_STACK
    (FRODO_SAMPLE_SUBROUTINE_SAFE 65536 (by arm_counts)) (by decide +kernel)

theorem FRODO_PREP_DOT_SUBROUTINE_STACK : stack_kept (entry frodo_prep_dot_mc) 0 :=
  stack_kept_of Solution.Arm.FRODO_PREP_DOT_SUBROUTINE_STACK
    (FRODO_PREP_DOT_SUBROUTINE_SAFE 976 1 (by arm_counts)) (by decide +kernel)

theorem FRODO_PREP_MLA_SUBROUTINE_STACK : stack_kept (entry frodo_prep_mla_mc) 0 :=
  stack_kept_of Solution.Arm.FRODO_PREP_MLA_SUBROUTINE_STACK
    (FRODO_PREP_MLA_SUBROUTINE_SAFE 976 1 (by arm_counts)) (by decide +kernel)

theorem FRODO_SA_DOT_SUBROUTINE_STACK : stack_kept (entry frodo_sa_dot_mc) 464 :=
  stack_kept_of Solution.Arm.FRODO_SA_DOT_SUBROUTINE_STACK
    (FRODO_SA_DOT_SUBROUTINE_SAFE 976 968 2 (by arm_counts)) (by decide +kernel)

theorem FRODO_SA_MLA_SUBROUTINE_STACK : stack_kept (entry frodo_sa_mla_mc) 464 :=
  stack_kept_of Solution.Arm.FRODO_SA_MLA_SUBROUTINE_STACK
    (FRODO_SA_MLA_SUBROUTINE_SAFE 976 968 2 (by arm_counts)) (by decide +kernel)

theorem FRODO_AS_DOT_SUBROUTINE_STACK : stack_kept (entry frodo_as_dot_mc) 464 :=
  stack_kept_of Solution.Arm.FRODO_AS_DOT_SUBROUTINE_STACK
    (FRODO_AS_DOT_SUBROUTINE_SAFE 976 968 1 (by arm_counts)) (by decide +kernel)

theorem FRODO_AS_MLA_SUBROUTINE_STACK : stack_kept (entry frodo_as_mla_mc) 464 :=
  stack_kept_of Solution.Arm.FRODO_AS_MLA_SUBROUTINE_STACK
    (FRODO_AS_MLA_SUBROUTINE_SAFE 976 968 2 (by arm_counts)) (by decide +kernel)

theorem FRODO_ROWS_AS_DOT_SUBROUTINE_STACK : stack_kept (entry frodo_rows_as_dot_mc) 64 :=
  stack_kept_of Solution.Arm.FRODO_ROWS_AS_DOT_SUBROUTINE_STACK
    (FRODO_ROWS_AS_DOT_SUBROUTINE_SAFE 976 2112 (by arm_counts)) (by decide +kernel)

theorem FRODO_ROWS_AS_MLA_SUBROUTINE_STACK : stack_kept (entry frodo_rows_as_mla_mc) 0 :=
  stack_kept_of Solution.Arm.FRODO_ROWS_AS_MLA_SUBROUTINE_STACK
    (FRODO_ROWS_AS_MLA_SUBROUTINE_SAFE 976 2112 (by arm_counts)) (by decide +kernel)

theorem FRODO_ROWS_SA_DOT_SUBROUTINE_STACK : stack_kept (entry frodo_rows_sa_dot_mc) 0 :=
  stack_kept_of Solution.Arm.FRODO_ROWS_SA_DOT_SUBROUTINE_STACK
    (FRODO_ROWS_SA_DOT_SUBROUTINE_SAFE 2112 952 976 24 (by arm_counts)) (by decide +kernel)

theorem FRODO_ROWS_SA_MLA_SUBROUTINE_STACK : stack_kept (entry frodo_rows_sa_mla_mc) 0 :=
  stack_kept_of Solution.Arm.FRODO_ROWS_SA_MLA_SUBROUTINE_STACK
    (FRODO_ROWS_SA_MLA_SUBROUTINE_SAFE 2112 952 976 24 (by arm_counts)) (by decide +kernel)

theorem FRODO_SQUEEZE2_SUBROUTINE_STACK : stack_kept (entry frodo_squeeze2_mc) 224 :=
  stack_kept_of Solution.Arm.FRODO_SQUEEZE2_SUBROUTINE_STACK
    (FRODO_SQUEEZE2_SUBROUTINE_SAFE 2112 12 (by arm_counts)) (by decide +kernel)

theorem FRODO_SQUEEZE3_SUBROUTINE_STACK : stack_kept (entry frodo_squeeze3_mc) 224 :=
  stack_kept_of Solution.Arm.FRODO_SQUEEZE3_SUBROUTINE_STACK
    (FRODO_SQUEEZE3_SUBROUTINE_SAFE 2112 12 (by arm_counts)) (by decide +kernel)

theorem FRODO_SQUEEZE4_SUBROUTINE_STACK : stack_kept (entry frodo_squeeze4_mc) 624 :=
  stack_kept_of Solution.Arm.FRODO_SQUEEZE4_SUBROUTINE_STACK
    (FRODO_SQUEEZE4_SUBROUTINE_SAFE 2112 12 (by arm_counts)) (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_STACK : stack_kept (entry sha3_keccak_f1600_x1_scalar_mc) 128 :=
  stack_kept_of Solution.Arm.SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_STACK
    SHA3_KECCAK_F1600_X1_SCALAR_SUBROUTINE_SAFE (by decide +kernel)

theorem SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_STACK : stack_kept (entry sha3_keccak_f1600_x1_sha3_mc) 64 :=
  stack_kept_of Solution.Arm.SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_STACK
    SHA3_KECCAK_F1600_X1_SHA3_SUBROUTINE_SAFE (by decide +kernel)

end Arm

end FrodoAsm.Witness.Runs
