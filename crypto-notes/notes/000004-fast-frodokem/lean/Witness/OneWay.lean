import Proof.Bridge.Arm.Call
import Proof.Bridge.Arm.Routines
import Proof.Bridge.Same
import Proof.Bridge.X86.Call
import Proof.Bridge.X86.Routines

/-! # No instruction of a routine both loads and stores -/

namespace FrodoAsm.Bridge

open Isa Isa.Core

private theorem one_way_of_at {A : Arch} {mc k At o p} (F : Fetches A) (C : Closed A mc k [] At)
    (a : At o p) :
    one_way A.c (mc.drop o) := fun m b i nx μ x hl al hc hμ hx ld => by
  obtain ⟨n, j, ν, hr, hν, ht, -⟩ := at_row (pc := 0) F C a
  cases (F.code hr hl al).symm.trans hc
  cases hν.symm.trans hμ
  simp only [tame, Bool.and_eq_true, hx, Option.all_some, ld] at ht
  simpa using ht.1.2

/-- The row after a row is in the set. -/
private theorem Closed.next {A : Arch} {mc k At o p n i} (C : Closed A mc k [] At) (a : At o p)
    (hr : A.read (mc.drop o) = some (n, i)) (lt : mc.drop o ≠ A.ret) : ∃ q, At (o + n) q := by
  obtain ⟨-, m, x, r, c⟩ := C o p a
  simp only [row, hr, Option.bind_some, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.map_eq_some_iff, Prod.mk.injEq] at r
  obtain ⟨μ, -, -, _, hl, rfl, rfl⟩ := r
  rename_i x
  cases x with
  | fall q => exact ⟨q, c⟩
  | branch t => exact ⟨p, c.1⟩
  | ret =>
    unfold leads at hl
    split at hl
    · exact absurd (Option.ite_none_right_eq_some.1 hl).1.1 lt
    · obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 (Option.ite_none_right_eq_some.1 hl).2
      cases h
    · cases (Option.ite_none_right_eq_some.1 hl).2
    · cases hl

namespace X86

private theorem one_way_of_fits {mc : List Byte} (h : fits mc) (o : Nat) (s : starts mc o) :
    one_way arch.c (mc.drop o) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨-, At, a, C⟩ := closed_of_passes h
  suffices ∃ p, At o p from let ⟨_, a⟩ := this; one_way_of_at fetches C a
  induction s with
  | first => exact ⟨_, a⟩
  | @next o i n _ d lt ih =>
    obtain ⟨p, a⟩ := ih
    obtain ⟨m, j, -, hr, -⟩ := at_row (pc := 0) fetches C a
    obtain ⟨h1, -, h2, -⟩ := read_sound hr
    have := Isa.X86.decode_append (t := (mc.drop o).drop m) (i := j) (by rw [h1]; exact h2)
    rw [List.take_append_drop, d, h1] at this
    cases this
    refine C.next a hr fun e => ?_
    rw [e] at d
    have := congrArg List.length e
    cases (show Isa.X86.decode arch.ret = some (Isa.X86.Dec.sI .ret [], 1) by decide +kernel).symm.trans d
    simp [arch] at this
    omega

open FrodoAsm.X86 in
theorem routines_one_way :
    ∀ mc ∈ [frodo_sample_mc, frodo_aes_as_aesni_mc, frodo_aes_as_vaes_mc, frodo_aes_as_vl_mc,
      frodo_aes_as_vnni_mc, frodo_aes_as_wino_mc, frodo_aes_sa_aesni_mc, frodo_aes_sa_vaes_mc,
      frodo_aes_sa_vl_mc, frodo_aes_sa_vnni_mc, frodo_aes_sa_wino_mc, frodo_rows_as_avx2_mc,
      frodo_rows_as_vl_mc, frodo_rows_as_vnni_mc, frodo_rows_sa_avx2_mc, frodo_rows_sa_vl_mc,
      frodo_rows_sa_vnni_mc, frodo_shake_rows4_avx2_mc, frodo_shake_rows4_vl_mc,
      frodo_shake_rows8_mc, frodo_sponge2_mc, sha3_keccak_f1600_x1_avx512_mc,
      sha3_keccak_f1600_x1_scalar_mc, sha3_keccak_f1600_x2_avx2_mc],
    ∀ o, starts mc o → one_way convention (mc.drop o) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨one_way_of_fits fits_frodo_sample, one_way_of_fits fits_frodo_aes_as_aesni,
    one_way_of_fits fits_frodo_aes_as_vaes, one_way_of_fits fits_frodo_aes_as_vl,
    one_way_of_fits fits_frodo_aes_as_vnni, one_way_of_fits fits_frodo_aes_as_wino,
    one_way_of_fits fits_frodo_aes_sa_aesni, one_way_of_fits fits_frodo_aes_sa_vaes,
    one_way_of_fits fits_frodo_aes_sa_vl, one_way_of_fits fits_frodo_aes_sa_vnni,
    one_way_of_fits fits_frodo_aes_sa_wino, one_way_of_fits fits_frodo_rows_as_avx2,
    one_way_of_fits fits_frodo_rows_as_vl, one_way_of_fits fits_frodo_rows_as_vnni,
    one_way_of_fits fits_frodo_rows_sa_avx2, one_way_of_fits fits_frodo_rows_sa_vl,
    one_way_of_fits fits_frodo_rows_sa_vnni, one_way_of_fits fits_frodo_shake_rows4_avx2,
    one_way_of_fits fits_frodo_shake_rows4_vl, one_way_of_fits fits_frodo_shake_rows8,
    one_way_of_fits fits_frodo_sponge2, one_way_of_fits fits_sha3_keccak_f1600_x1_avx512,
    one_way_of_fits fits_sha3_keccak_f1600_x1_scalar,
    one_way_of_fits fits_sha3_keccak_f1600_x2_avx2⟩

end X86

namespace Arm

private theorem one_way_of_fits {mc : List Byte} (h : fits mc) (o : Nat) (lt : o < mc.length) (al : o % 4 = 0) :
    one_way arch.c (mc.drop o) := by
  obtain ⟨k, h⟩ := h
  obtain ⟨-, At, a, C⟩ := closed_of_passes h
  obtain ⟨n, rfl⟩ := Nat.dvd_of_mod_eq_zero al
  suffices ∃ p, At (4 * n) p from let ⟨_, a⟩ := this; one_way_of_at fetches C a
  clear al
  induction n with
  | zero => exact ⟨_, a⟩
  | succ n ih =>
    obtain ⟨p, a⟩ := ih (by omega)
    obtain ⟨m, j, -, hr, -⟩ := at_row (pc := 0) fetches C a
    cases (read_sound hr).1
    refine C.next a hr fun e => ?_
    have := congrArg List.length e
    simp [arch] at this
    omega

open FrodoAsm.Arm in
theorem routines_one_way :
    ∀ mc ∈ [frodo_sample_mc, frodo_prep_dot_mc, frodo_prep_mla_mc, frodo_sa_dot_mc, frodo_sa_mla_mc,
      frodo_as_dot_mc, frodo_as_mla_mc, frodo_rows_as_dot_mc, frodo_rows_as_mla_mc,
      frodo_rows_sa_dot_mc, frodo_rows_sa_mla_mc, frodo_squeeze2_mc, frodo_squeeze3_mc,
      frodo_squeeze4_mc, sha3_keccak_f1600_x1_scalar_mc, sha3_keccak_f1600_x1_sha3_mc],
    ∀ o < mc.length, o % 4 = 0 → one_way convention (mc.drop o) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨one_way_of_fits fits_frodo_sample, one_way_of_fits fits_frodo_prep_dot,
    one_way_of_fits fits_frodo_prep_mla, one_way_of_fits fits_frodo_sa_dot,
    one_way_of_fits fits_frodo_sa_mla, one_way_of_fits fits_frodo_as_dot,
    one_way_of_fits fits_frodo_as_mla, one_way_of_fits fits_frodo_rows_as_dot,
    one_way_of_fits fits_frodo_rows_as_mla, one_way_of_fits fits_frodo_rows_sa_dot,
    one_way_of_fits fits_frodo_rows_sa_mla, one_way_of_fits fits_frodo_squeeze2,
    one_way_of_fits fits_frodo_squeeze3, one_way_of_fits fits_frodo_squeeze4,
    one_way_of_fits fits_sha3_keccak_f1600_x1_scalar,
    one_way_of_fits fits_sha3_keccak_f1600_x1_sha3⟩

end Arm

end FrodoAsm.Bridge
