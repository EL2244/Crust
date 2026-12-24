import Proof.Bridge.Arm.Base

/-! # Arithmetic on general registers, and branches -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core Isa.A64 Isa.A64.Decode FrodoAsm.Arm

variable {s : ArmState} {t : State}

theorem ofNat_lt {k : Nat} (h : k ≤ 64) : (BitVec.ofNat 64 k).toNat = k := Nat.mod_eq_of_lt (by omega)

theorem val_lsl (R : Rel s t) (m : BitVec 5) (k : BitVec 6) :
    val s t (shifted 64 .lsl (zreg m) k.toNat) = ((Term.zsrc m).read s).x <<< k.toNat := by
  have := k.isLt
  unfold shifted
  split
  next h => arm_values R [beq_iff_eq.1 h]; exact (BitVec.shiftLeft_zero _).symm
  next => arm_values R [E.trunc, Nat.lt_irrefl, ite_false, ofNat_lt (Nat.le_of_lt this), this,
    ite_true]

theorem shr_or_shl (x y : W) {k : Nat} (h : k < 64) :
    x >>> k ||| y <<< (64 - k) = (bits_at (glue y x : BitVec (2 * 64)) k 64 : W) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [bits_at, glue, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
  by_cases c : k + i < 64
  · simp [c, hi, show i < 64 - k by omega, show k + i < 128 by omega]
  · simp [c, hi, show ¬ i < 64 - k by omega, show k + i < 128 by omega,
      BitVec.getLsbD_of_ge x (k + i) (by omega), show i - (64 - k) = k + i - 64 by omega]

theorem val_ror (R : Rel s t) (m : BitVec 5) (k : BitVec 6) :
    val s t (shifted 64 .ror (zreg m) k.toNat) = ((Term.zsrc m).read s).x.rotateRight k.toNat := by
  have := k.isLt
  unfold shifted
  split
  next h => arm_values R [beq_iff_eq.1 h]; simp [BitVec.rotateRight_def]
  next h =>
    have : 64 - k.toNat < 64 := by have := mt beq_iff_eq.2 h; omega
    arm_values R [E.trunc, Nat.lt_irrefl, ite_false, ofNat_lt (Nat.le_of_lt this),
      ofNat_lt (Nat.le_of_lt k.isLt),
      this, k.isLt, ite_true]
    rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt k.isLt]

theorem add_neg12 (x : W) (i : BitVec 12) :
    x + BitVec.ofNat 64 (Term.W - i.toNat) = x - BitVec.ofNat 64 i.toNat := by
  have := i.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, Term.W]
  omega

theorem addi_sound : C.addi.sound := by
  intro w n h
  cases h
  apply sim_addc
  · arm_effect [C.addi]
  exact fun s t R => by arm_values R []

theorem subi_sound : C.subi.sound := by
  intro w n h
  cases h
  apply sim_addc
  · arm_effect [C.subi]
  exact fun s t R => by arm_values R [add_neg12]

/-- The zero flag of a subtraction says that the operands are equal. -/
theorem sub_zero (x y : W) : decide (x = y) = (W.ofBool (decide (x - y = 0)) != 0) := by
  rw [show (0 : W) = 0#64 from rfl, ofBool_ne, decide_eq_decide]
  bv_omega

theorem subsi_sound : C.subsi.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  apply sim_sets
  · arm_effect [C.subsi, wr_x hc]
  refine fun s t R => ⟨_, _, _, rfl, ?_⟩
  rw [List.map_append, setAll_append]
  refine (R.regs.setx _ ?_).setf ?_
  · arm_values R [add_neg12]; rfl
  · arm_values R [E.trunc, Nat.lt_irrefl, ite_false]
    exact sub_zero ..

theorem cmpr_sound : C.cmpr.sound := by
  intro w n h
  cases h
  apply sim_sets (sets := subFlags 64 (zreg (fld 5 w)) (zreg (fld 16 w)) (.c 0)
    ((zreg (fld 5 w)).sub (zreg (fld 16 w))))
  · arm_effect [C.cmpr]
  refine fun s t R => ⟨_, _, _, rfl, R.regs.setf ?_⟩
  arm_values R [E.trunc, Nat.lt_irrefl, ite_false]
  exact sub_zero ..

theorem addr_sound : C.addr.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  apply sim_gen
  · arm_effect [C.addr, wr_x hc]
  exact fun s t R => by rw [Term.FX.eval, ← val_lsl R]; arm_values R []

theorem eorx_ror_sound : C.eorx_ror.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  apply sim_gen
  · arm_effect [C.eorx_ror, wr_x hc]
  exact fun s t R => by rw [Term.FX.eval, ← val_ror R]; arm_values R []

theorem bicx_ror_sound : C.bicx_ror.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  apply sim_gen
  · arm_effect [C.bicx_ror, wr_x hc, E.trunc]
  exact fun s t R => by
    rw [Term.FX.eval, ← val_ror R]; arm_values R [BitVec.xor_allOnes, Nat.lt_irrefl, ite_false]

theorem movx_sound : C.movx.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  apply sim_addc (e := .or (.c 0) (zreg (fld 16 w)))
  · arm_effect [C.movx, wr_x hc.1]
  refine fun s t R => ?_
  show _ = 0#64 ||| val s t (zreg _)
  rw [val, eval_x R hc.2, BitVec.add_zero, BitVec.zero_or]

theorem movz_sound : C.movz.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  have := (w.extractLsb' 5 16).isLt
  apply sim_setc
  arm_effect [C.movz, wr_x hc, show ¬ 2 ^ 16 ≤ (w.extractLsb' 5 16).toNat by omega]

theorem val_extr (R : Rel s t) (n m : BitVec 5) (k : BitVec 6) :
    Term.FX.extr.eval k.toNat ((Term.zsrc n).read s) ((Term.zsrc m).read s) =
      val s t (if k.toNat == 0 then zreg m else
        (E.or ((zreg m).shr k.toNat) ((zreg n).shl (64 - k.toNat))).trunc 64) := by
  have := k.isLt
  rw [Term.FX.eval, Nat.mod_eq_of_lt this]
  split
  next h =>
    arm_values R [beq_iff_eq.1 h]
    exact (shr_or_shl _ _ (by decide)).symm.trans (by simp)
  next h =>
    have h' : 64 - k.toNat < 64 := by have := mt beq_iff_eq.2 h; omega
    arm_values R [E.trunc, Nat.lt_irrefl, ite_false, ofNat_lt (Nat.le_of_lt h'),
      ofNat_lt (Nat.le_of_lt this), this, h', ite_true]
    exact (shr_or_shl _ _ this).symm

theorem extr_same (x : Term.V) (k : Nat) (y : Term.V) :
    Term.FX.ror.eval k x y = Term.FX.extr.eval k x x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [Term.FX.eval, bits_at, glue, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append, BitVec.getLsbD_rotateRight]
  grind

theorem ror_sound : C.ror.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  split
  all_goals
    apply sim_gen
    · arm_effect [C.ror, wr_x hc]
  next e => exact fun s t R => by rw [extr_same, ← val_extr R, ← show fld 5 w = fld 16 w from e]
  next => exact fun s t R => val_extr R ..

theorem lsl_sound : C.lsl.sound := by
  intro w n h
  obtain ⟨hc, h⟩ := Option.ite_none_right_eq_some.1 h
  cases h
  apply sim_gen
  · arm_effect [C.lsl, wr_x hc.1, show ¬ (w.extractLsb' 16 6).toNat ≤ imm6 w by have := hc.2; simp only [imm6]; omega]
  refine fun s t R => ?_
  have e := hc.2
  simp only [imm6, Term.FX.eval]
  generalize w.extractLsb' 10 6 = a, w.extractLsb' 16 6 = b at e ⊢
  have := b.isLt
  have h' : 64 - b.toNat < 64 := by omega
  arm_values R [E.trunc, Nat.lt_irrefl, ite_false, ofNat_lt (Nat.le_of_lt h'), h', ite_true, e]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [ext_eq, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  grind

theorem nop_sound : C.nop.sound := by
  intro w n h
  cases h
  exact sim_sets (sets := []) rfl fun s t R => ⟨_, _, _, rfl, R.regs⟩

/-! ## Branches -/

theorem sim_branch {i : Instr} {c : E} {w : BitVec 32} {p : ArmState → Bool}
    (hm : Instr.effect i = some { next := .branch c (.add .next (.c (branch_offset w - 4))) })
    (h : ∀ s t, Rel s t → p s = (val s t c != 0)) : Sim (branch_if p w) i := by
  refine ⟨_, hm, fun s t u R => .inr
    ⟨⟨t.reg, t.mem, if p s then s.PC - 4 + branch_offset w else s.PC⟩,
      ⟨t.rip, 0, 0, false, []⟩, ?_, _, rfl, R.regs.rel' R.mem, rfl, rfl⟩⟩
  have e : s.PC - 4 + branch_offset w = s.PC + (branch_offset w - 4) := by bv_omega
  rw [e, h s t R]
  simp only [bne_iff_ne, ite_not]
  rfl

theorem sim_bne (w : BitVec 32) : Sim (branch_if (fun s => !s.z) w) (bne w) := by
  refine sim_branch rfl fun s t R => ?_
  rw [R.z]
  arm_values R [Cond.holds, flagNot, E.reg]
  rw [show (0 : W) = 0#64 from rfl, ofBool_ne, Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem sim_cbz (w : BitVec 32) :
    Sim (branch_if (fun s => ((Term.zsrc (fld 0 w)).read s).x == 0#64) w) (cbz w) := by
  refine sim_branch (c := .op1 .eqz (zreg (fld 0 w))) (by arm_effect [Operand.target]) fun s t R => ?_
  arm_values R []
  exact (ofBool_ne _).symm

theorem sim_ret : Sim (fun s s' => s' = jump_to s (s.registers 30#5)) (plain .ret) := by
  refine ⟨_, rfl, fun s t u R => .inr ⟨⟨t.reg, t.mem, s.registers 30⟩, ⟨t.rip, 0, 0, false, []⟩,
    ?_, _, rfl, R.regs.rel' R.mem, rfl, rfl⟩⟩
  rw [R.gpr 30]; rfl

end FrodoAsm.Bridge.Arm
