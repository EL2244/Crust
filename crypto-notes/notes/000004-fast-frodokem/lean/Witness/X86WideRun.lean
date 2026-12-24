import Proof.X86.WideAt
import Proof.X86.WideEval
import Proof.X86.WideLanes

/-!
# Tests of the run in registers of 512 bits

One pass of a small loop: the last round of AES on four lanes, a sum of products with a broadcast,
a store, a load through the store, and the count.
-/

namespace FrodoAsm.X86

open trace_event

/-- A vector register of 512 bits as an operand. -/
private abbrev zmm (n : BitVec 5) : operand := VecReg n V512

/-- An address from a register. -/
private abbrev at_reg (r : BitVec 4) (d : BitVec 64) : address_form := Ea r none d

private def pass : List instruction := [
  VPXORQ (zmm 16) (zmm 1) (InMem M512 (at_reg 6 0)),
  VAESENCLAST (zmm 16) (zmm 16) (zmm 2),
  VPBROADCASTD (zmm 18) (InMem M32 (at_reg 2 4)),
  VPDPWSSD (zmm 17) (zmm 16) (zmm 18),
  VMOVDQU64 (InMem M512 (at_reg 7 64)) (zmm 17),
  VPADDW (zmm 3) (zmm 3) (InMem M512 (at_reg 7 0)),
  VPXORQ (zmm 16) (zmm 16) (zmm 16),
  ADD (GenReg 6 G64) (Imm8 64),
  SUB (GenReg 1 G64) (Imm8 1)]

theorem pass_all_wide_class : pass.all wide_class = true := by decide +kernel

-- The addresses are of the registers 2, 6 and 7, and the count in register 1 gives the flag.
theorem pass_known_addresses_flag : pass.foldl (fun T i => T.bind (known_step i)) (some ⟨[1, 2, 6, 7], false⟩) =
    some ⟨[1, 2, 6, 7], true⟩ := by decide +kernel

-- An address that is not known is refused.
theorem pass_unknown_address_refused :
    pass.foldl (fun T i => T.bind (known_step i)) (some ⟨[1, 2, 7], false⟩) = none := by
  decide +kernel

-- The flag is not known after an instruction whose flag is not followed.
theorem xor_flag_not_known : known_step (XOR (GenReg 0 G64) (GenReg 1 G64)) ⟨[0, 1], true⟩ =
    some ⟨[0, 1], false⟩ := by decide +kernel

/-- The accumulator after the pass. -/
private def acc (v : wide_state) : BitVec 512 :=
  wmap3 V512 pdpwssd (v.zmm 17#5)
    (wmap2 V512 aesenclast
      (wmap2 V512 pxor (v.zmm 1#5) (load512 (v.regs 6#4) v.mem)) (v.zmm 2#5))
    (wdup V512 (pdup 32) (replicate_to (load32 (v.regs 2#4 + 4#64) v.mem)))

/-- The evaluation: `load_store` takes the last load past the store. -/
private theorem pass_run (v : wide_state) :
    (wide_run pass v).zmm 17#5 = acc v ∧ (wide_run pass v).zmm 16#5 = 0#512 ∧
      (wide_run pass v).zmm 3#5 =
        wmap2 V512 paddw (v.zmm 3#5) (load512 (v.regs 7#4) v.mem) ∧
      (wide_run pass v).mem = store512 (v.regs 7#4 + 64#64) (acc v) v.mem ∧
      (wide_run pass v).regs 6#4 = v.regs 6#4 + 64#64 ∧
      (wide_run pass v).zf = some (decide (v.regs 1#4 = 1#64)) ∧
      (wide_run pass v).ev = [Loads (v.regs 7#4) 64, Stores (v.regs 7#4 + 64#64) 64,
        Loads (v.regs 2#4 + 4#64) 4, Loads (v.regs 6#4) 64] ++ v.ev := by
  obtain ⟨r, z, zf, m, ev⟩ := v
  rw [file16_eta r, file32_eta z]
  wide_eval pass [acc, load_store, List.cons_append, List.nil_append, and_self]

/-- A word of a lane of a register, for any lane and any word. -/
theorem pass_paddw_lane_word (v : wide_state) {l j : Nat} (hl : l < wlanes V512) (hj : j < 8) :
    field 16 (zlane ((wide_run pass v).zmm 3#5) l) j =
      field 16 (zlane (v.zmm 3#5) l) j +
        load16 (v.regs 7#4 + BitVec.ofNat 64 (16 * l) + BitVec.ofNat 64 (2 * j)) v.mem := by
  simp only [pass_run, zlane_wmap2 hl, field_paddw hj, zlane_read512 hl, field16_read128 hj]

/-- The low half of a stored sum is the sum before and two products, modulo `2 ^ 16`. -/
theorem pass_stored_sum_low_half (v : wide_state) {l j : Nat} (hl : l < wlanes V512) (hj : j < 4) (a : BitVec 32)
    (s : BitVec 32) (hs : load32 (v.regs 2#4 + 4#64) v.mem = s)
    (ha : field 32 (aesenclast (pxor (zlane (v.zmm 1#5) l)
      (load128 (v.regs 6#4 + BitVec.ofNat 64 (16 * l)) v.mem)) (zlane (v.zmm 2#5) l)) j
        = a) :
    field 16 (field 32 (load128 (v.regs 7#4 + 64#64 + BitVec.ofNat 64 (16 * l))
        (wide_run pass v).mem) j) 0 =
      field 16 (field 32 (zlane (v.zmm 17#5) l) j) 0 +
        (field 16 a 0 * field 16 s 0 + field 16 a 1 * field 16 s 1) := by
  have hd : field 32 (pdup 32 (replicate_to s)) j = s :=
    (field_pdup (by omega) _).trans (field_duplicate_self s (by decide))
  simp only [pass_run, read128_write512 hl, acc, zlane_wmap3 hl, zlane_wmap2 hl, zlane_read512 hl,
    hs, zlane_wdup hl, zlane_duplicate s rfl (Nat.zero_lt_succ 3), field_pdpwssd hj,
    ha, hd, field_add32, field_madd32]

end FrodoAsm.X86
