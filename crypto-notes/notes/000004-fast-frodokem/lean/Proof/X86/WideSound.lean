import Proof.X86.WideFrame
import Proof.X86.MemOperands
import Proof.X86.Step
import Proof.Common.Lanes16

/-!
# The model steps as `wide_step` does

`wide_step_sound` is that an instruction of `wide_class` leaves the state that `wide_step` gives,
also from a state whose zero flag is not followed. The other lemmas give parts of registers.
-/

namespace FrodoAsm.X86

/-- An operation from a state whose zero flag is `z` leaves what it leaves from a state that
knows that flag or does not follow it. -/
theorem wide_operation.step_known (p : wide_operation) (v : wide_state) {z : Bool}
    (h : zf_holds v.zf z) {ip : BitVec 64} {masks : BitVec 3 → BitVec 64} {s : X86State}
    (hs : wide_after ip masks (p.step { v with zf := some z }) s) :
    wide_after ip masks (p.step v) s := by
  have kept {y : Bool} (hy : zf_holds (some z) y) : zf_holds v.zf y :=
    fun b hb => (hy z rfl).trans (h b hb)
  have flag (f : zero_flag) (a b c : BitVec 64) {y : Bool}
      (hy : zf_holds (f.after (some z) a b c) y) : zf_holds (f.after v.zf a b c) y := by
    cases f <;> first | exact kept hy | exact hy
  obtain ⟨y, rfl, hy⟩ := hs
  cases p <;> first | exact ⟨y, rfl, kept hy⟩ | exact ⟨y, rfl, flag _ _ _ _ hy⟩

/-- The step of an instruction of the class is `wide_step`, from every state. -/
theorem wide_step_sound {i : instruction} (h : wide_class i = true) (ip : BitVec 64)
    (regs : BitVec 4 → BitVec 64) (simd : BitVec 5 → BitVec 512) (masks : BitVec 3 → BitVec 64)
    (fl : Bool) (mem : Memory) (ev : List trace_event) (zf : Option Bool) (hz : zf_holds zf fl) :
    after (x86_effect i ⟨ip, regs, simd, masks, fl, mem, ev⟩)
      (wide_after ip masks (wide_step i ⟨regs, simd, zf, mem, ev⟩)) := by
  have e (s' : X86State) : x86_effect i ⟨ip, regs, simd, masks, fl, mem, ev⟩ s' ↔
      wide_after ip masks (wide_step i ⟨regs, simd, some fl, mem, ev⟩) s' := by
    unfold x86_effect
    split
    · cases h
    · cases h
    · cases h
    · exact and_iff_right h
  refine ⟨⟨_, (e _).2 ⟨(wide_step i ⟨regs, simd, some fl, mem, ev⟩).zf.getD false, rfl,
    fun b hb => by rw [hb]; rfl⟩⟩, fun s' hs => ?_⟩
  exact wide_operation.step_known (wide_op i) ⟨regs, simd, zf, mem, ev⟩ hz ((e s').1 hs)

/-! ## Parts of registers -/

/-- A lane of the low 256 bits of a register. -/
theorem bits_at_ymm (x : BitVec 512) {l : Nat} (hl : l < 2) :
    (bits_at (zero_ext x : BitVec 256) (128 * l) 128 : BitVec 128) = zlane x l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 128 * l + i < 256 := by omega
  simp only [getLsbD_zlane, zero_ext, bits_at, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, h, decide_true, Bool.true_and]

/-- The low bits of a word are its field at bit 0. -/
theorem extractLsb'_zero_eq_zx {m n : Nat} (x : BitVec m) :
    x.extractLsb' 0 n = zero_ext x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [zero_ext, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hi, decide_true,
    Bool.true_and, Nat.zero_add]

/-- A function of lanes at 512 bits. -/
theorem lanes128_512 (f : BitVec 128 → BitVec 128 → BitVec 128) (x y : BitVec 512) :
    lanes128 f x y = both4 f x y := ite_eq_left rfl

end FrodoAsm.X86
