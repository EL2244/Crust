import Proof.Arm.SimAttr
import Proof.Model.Arm.Step

/-! # The arguments and the alignment of the stack in a call of aarch64 -/

namespace FrodoAsm.Arm

attribute [arm_sim] passes_args
attribute [arm_sim] List.length_cons List.length_nil List.range_succ List.range_zero
  List.map_append List.map_cons List.map_nil List.nil_append List.cons_append List.cons.injEq
  and_true

theorem aligned_16_add {a : BitVec 64} (h : aligned 16 a) (k : Nat) (hk : 16 ∣ k) :
    aligned 16 (a + BitVec.ofNat 64 k) := by
  unfold aligned at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem aligned_16_sub {a : BitVec 64} (h : aligned 16 a) (k : Nat) (hk : 16 ∣ k) :
    aligned 16 (a - BitVec.ofNat 64 k) := by
  unfold aligned at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

end FrodoAsm.Arm
