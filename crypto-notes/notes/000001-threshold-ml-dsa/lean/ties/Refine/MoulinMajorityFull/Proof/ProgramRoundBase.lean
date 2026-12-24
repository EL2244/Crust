import Refine.MoulinMajorityFull.Proof.ProgramIs
import Rust.MoulinMajorityFull.Funs.Program
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Prog.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result
open Classical Finset Shared.Games Moulin.Proof MoulinMajority

theorem pow32_le : (2 : ℕ) ^ 32 ≤ 2 ^ System.Platform.numBits :=
  Nat.pow_le_pow_right (by norm_num) (by rcases System.Platform.numBits_eq with e | e <;> omega)
@[simp] theorem usize_of_u32 (x : U32) : (UScalar.cast UScalarTy.Usize x).val = x.val := by
  have := x.hBounds
  simp only [UScalar.cast_val_eq, UScalarTy.numBits] at this ⊢
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le this pow32_le)
theorem wire_spec (w : program.Wires) (lists : Slice program.Wire) (i : Usize) (hi : i.val < w.len.val)
    (hr : w.listed.val = 0 → w.at.val + w.step.val * i.val < 2 ^ 32)
    (hl : w.listed.val ≠ 0 → w.at.val + i.val < lists.val.length) :
    program.Wires.wire w lists i ⦃ r => r.val = (wv w).get (lists.val.map (·.val)) i.val ⦄ := by
  unfold program.Wires.wire
  have hlen := w.len.hBounds
  have hiu : i.val < 4294967296 := by scalar_tac
  by_cases e : w.listed.val = 0
  · have h1 := hr e
    rw [if_pos (UScalar.eq_of_val_eq (by rw [e]; rfl))]
    step*
    simp only [wv, Wv.get, e, if_true, UScalar.cast_val_eq, i3_post, i2_post, i1_post]
    have a1 : i.val % 2 ^ UScalarTy.U32.numBits = i.val := Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    rw [a1]
    exact Nat.mod_eq_of_lt (lt_of_lt_of_le h1 (by simpa [UScalarTy.numBits] using pow32_le))
  · have h1 := hl e
    have e2 : ¬ w.listed = 0#u32 := fun x => e (by rw [x]; rfl)
    simp only [e2, if_false, Std.lift, bind_tc_ok]
    step as ⟨i2, h2⟩
    step as ⟨x, hx⟩
    rw [usize_of_u32, hx]
    simp only [usize_of_u32] at h2
    simp only [wv, Wv.get, e, if_false, one_ne_zero]
    rw [List.getD_eq_getElem _ _ (by simpa using h1), List.getElem_map]
    simp [h2]
end Refine.MoulinMajorityFull.Prog.Round
