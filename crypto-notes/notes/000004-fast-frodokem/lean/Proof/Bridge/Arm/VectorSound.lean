import Proof.Bridge.Arm.VectorMoves

/-! # The classes of instructions on vectors -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core Isa.A64 Isa.A64.Decode FrodoAsm.Arm

theorem add16_sound : C.add16.sound := by
  intro w n h
  cases h
  exact sim_add16 ..

theorem add64_sound : C.add64.sound := by
  intro w n h
  cases h
  exact sim_add64 ..

theorem sub16_sound : C.sub16.sound := by
  intro w n h
  cases h
  exact sim_sub16 ..

theorem cmhi16_sound : C.cmhi16.sound := by
  intro w n h
  cases h
  exact sim_cmhi16 ..

theorem sdot_sound : C.sdot.sound := by
  intro w n h
  cases h
  exact sim_sdot _ _ _ (by bv_omega)

theorem and_sound : C.and.sound := by
  intro w n h
  cases h
  exact sim_and ..

theorem bic_sound : C.bic.sound := by
  intro w n h
  cases h
  exact sim_bic ..

theorem eor_sound : C.eor.sound := by
  intro w n h
  cases h
  exact sim_eor ..

theorem shl16_sound : C.shl16.sound := by
  intro w n h
  cases h
  exact sim_shl16 _ _ (BitVec.isLt _)

theorem shl32_sound : C.shl32.sound := by
  intro w n h
  cases h
  exact sim_shl32 _ _ (BitVec.isLt _)

theorem shl64_sound : C.shl64.sound := by
  intro w n h
  cases h
  exact sim_shl64 _ _ (BitVec.isLt _)

theorem sri64_sound : C.sri64.sound := by
  intro w n h
  cases h
  exact sim_sri64 _ _ (Nat.sub_pos_of_lt (BitVec.isLt _)) (Nat.sub_le ..)

theorem aese_sound : C.aese.sound := by
  intro w n h
  cases h
  exact sim_aese ..

theorem aesmc_sound : C.aesmc.sound := by
  intro w n h
  cases h
  exact sim_aesmc ..

theorem eor3_sound : C.eor3.sound := by
  intro w n h
  cases h
  exact sim_eor3 ..

theorem bcax_sound : C.bcax.sound := by
  intro w n h
  cases h
  exact sim_bcax ..

theorem rax1_sound : C.rax1.sound := by
  intro w n h
  cases h
  exact sim_rax1 ..

theorem xar_sound : C.xar.sound := by
  intro w n h
  cases h
  exact sim_xar ..

theorem dupxh_sound : C.dupxh.sound := by
  intro w n h
  cases h
  exact sim_dupxh ..

theorem dupxd_sound : C.dupxd.sound := by
  intro w n h
  cases h
  exact sim_dupxd ..

theorem duph_sound : C.duph.sound := by
  intro w n h
  cases h
  exact sim_duph _ _ (BitVec.isLt _)

theorem insd0_sound : C.insd0.sound := by
  intro w n h
  cases h
  exact sim_insd _ _ (i := 0) (by decide)

theorem insd1_sound : C.insd1.sound := by
  intro w n h
  cases h
  exact sim_insd _ _ (i := 1) (by decide)

theorem movi0_sound : C.movi0.sound := by
  intro w n h
  cases h
  exact sim_movi _ 0

theorem trn1b_sound : C.trn1b.sound := by
  intro w n h
  cases h
  exact sim_trn1_8 ..

theorem trn1h_sound : C.trn1h.sound := by
  intro w n h
  cases h
  exact sim_trn1_16 ..

theorem trn1s_sound : C.trn1s.sound := by
  intro w n h
  cases h
  exact sim_trn1_32 ..

theorem trn1d_sound : C.trn1d.sound := by
  intro w n h
  cases h
  exact sim_trn1_64 ..

theorem trn2b_sound : C.trn2b.sound := by
  intro w n h
  cases h
  exact sim_trn2_8 ..

theorem trn2h_sound : C.trn2h.sound := by
  intro w n h
  cases h
  exact sim_trn2_16 ..

theorem trn2s_sound : C.trn2s.sound := by
  intro w n h
  cases h
  exact sim_trn2_32 ..

theorem trn2d_sound : C.trn2d.sound := by
  intro w n h
  cases h
  exact sim_trn2_64 ..

theorem uzp1b_sound : C.uzp1b.sound := by
  intro w n h
  cases h
  exact sim_uzp1_8 ..

theorem uzp1h_sound : C.uzp1h.sound := by
  intro w n h
  cases h
  exact sim_uzp1_16 ..

theorem uzp1s_sound : C.uzp1s.sound := by
  intro w n h
  cases h
  exact sim_uzp1_32 ..

theorem uzp2b_sound : C.uzp2b.sound := by
  intro w n h
  cases h
  exact sim_uzp2_8 ..

theorem uzp2s_sound : C.uzp2s.sound := by
  intro w n h
  cases h
  exact sim_uzp2_32 ..

theorem umov0_sound : C.umov0.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact sim_umov hc _ (by decide)

theorem umov1_sound : C.umov1.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  exact sim_umov hc _ (by decide)

theorem mlah_sound : C.mlah.sound := by
  intro w n h
  cases h
  have e : (w.extractLsb' 16 4).toNat = (zero_ext (w.extractLsb' 16 4) : BitVec 5).toNat :=
    (BitVec.toNat_setWidth_of_le (by decide)).symm
  simp only [C.mlah]
  rw [e]
  exact sim_mla16 _ _ _ (by bv_omega)

theorem movib_sound : C.movib.sound := by
  intro w n h
  cases h
  have e : ∀ b : BitVec 8, BitVec.ofNat 64 (b.toNat * 0x101010101010101) =
      BitVec.ofNat 64 (replicate_to (b.setWidth 8) : BitVec 64).toNat := by
    decide +kernel
  simp only [C.movib]
  rw [e]
  exact sim_movi ..

end FrodoAsm.Bridge.Arm
