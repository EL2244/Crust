import CellSpec.HighRowRelation
import CellSpec.HighRowDump
import BlakeMatrices.Block
/-! The 256 rows 187-190 of the built block, stated apart from the other rows of the block. -/
set_option maxRecDepth 100000
namespace Cell
open Bits GeneratorSemantics BlakeCompression
variable (z : Nat → BitVec 64)
def SatHi : Prop := ∀ j < 4, ∀ i < 64, (ev z (row UpperBlocks.A j i) && ev z (row UpperBlocks.B j i)) = ev z (row UpperBlocks.C j i)
/-- all rows of the built block -/
def Full : Prop := Block.Sat z ∧ SatHi z
def hiR (q : Nat) : R := (.bc (63*256+167), .xor (.xor (.var (360+q)) (.var (352+q))) (rdE (allS 7 0 s0) (q+8)), .zero)
def okH (q : Nat) : Bool := (List.range 32).all fun i =>
  ok (row UpperBlocks.A (q/2) (32*(q%2)+i)) (sym (hiR q).1 i) && ok (row UpperBlocks.B (q/2) (32*(q%2)+i)) (sym (hiR q).2.1 i) && ok (row UpperBlocks.C (q/2) (32*(q%2)+i)) (sym (hiR q).2.2 i)
theorem cHi : (List.range 8).all okH = true := by decide +kernel
theorem hi_hold (h : SatHi z) (q) (hq : q < 8) : Hold z (hiR q) := by
  have c := List.all_eq_true.1 cHi q (List.mem_range.2 hq)
  simp only [okH, List.all_eq_true, List.mem_range, Bool.and_eq_true] at c
  unfold Hold; rw [BitVec.eq_of_getLsbD_eq_iff]; intro i hi
  obtain ⟨⟨a, b⟩, d⟩ := c i hi
  have := h (q/2) (by omega) (32*(q%2)+i) (by omega)
  rwa [ok_ev z a, ok_ev z b, ok_ev z d, sym_val z _ i hi, sym_val z _ i hi, sym_val z _ i hi, ← BitVec.getLsbD_and] at this
theorem hi_sound (h : Full z) : HiRel z := by
  intro h1 h2
  have f := (all_iff z 7 0 s0 m0).2 ((Block.sat_iff z).1 h.1).1
  rw [Block.m0_val, Block.s0_val] at f
  have iv : Block.iv z = IV := by unfold Block.iv Block.oneBit; simp [h1]
  rw [iv] at f
  replace f : (allS 7 0 s0).map (val z) = rounds 7 (halves z 352 8 ++ IV.take 4 ++ [(z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]) (halves z 336 16) := f
  rw [← f, show halves z 360 8 = (List.range 8).map (fun i => hv z (360+i)) from rfl, List.map_inj_left]
  intro q hq; have hq := List.mem_range.1 hq
  have k := hi_hold z h.2 q hq
  have c : col z ((63*256+167) % 16384) = true := h2
  simp only [hiR, Hold, val, val_rd, c, Block.ones_and, if_true] at k
  have e : ∀ q < 8, rd (halves z 352 8) q = hv z (352+q) := by
    intro q hq; match q, hq with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [e q hq, ← BitVec.xor_eq_zero_iff.1 k, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
end Cell
#print axioms Cell.hi_sound
