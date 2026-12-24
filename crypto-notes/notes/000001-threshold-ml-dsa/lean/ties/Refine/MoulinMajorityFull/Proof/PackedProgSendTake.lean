import Refine.MoulinMajorityFull.Proof.ProgramBase
import Rust.MoulinMajorityFull.Funs.PackedProgram
import Rust.Std.DefaultsSpec
open moulin_majority_full
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result Classical MoulinMajority

def takeFirst (c : packed.program.Packed) (ties : Bool) : ℕ :=
  if ties then c.layout.width.val * c.layout.mixing.val + c.layout.cx.val + c.ties.val
  else c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) + c.zeros.val
def takeEnd (c : packed.program.Packed) (ties : Bool) : ℕ :=
  if ties then c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) else c.layout.covers.val

theorem take_loop_spec (count first : Usize) (numbers : alloc.vec.Vec U32) (hn : numbers.val = [])
    (hb : first.val + count.val < 2 ^ 31) :
    packed.program.Packed.take_loop { start := 0#usize, «end» := count } first numbers
      ⦃ r => r.val.map (·.val) = (List.range count.val).map (first.val + ·) ⦄ := by
  unfold packed.program.Packed.take_loop
  refine Loop.range_loop _ count.val (fun j (w : alloc.vec.Vec U32) => w.val.map (·.val) = (List.range j).map (first.val + ·)) _ _ _
    rfl (by simp) (by simp [hn]) ?_ ?_
  · rintro i it it' w hi e hI
    dsimp only
    simp only [packed.program.Packed.take_loop.body, e, bind_tc_ok]
    have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
    have hlen : w.val.length = i.val := by simpa using congrArg List.length hI
    step as ⟨q, hq⟩
    step as ⟨q32, hq32⟩
    step as ⟨w1, hw1⟩
    refine ⟨w1, rfl, ?_⟩
    have hc : q32.val = q.val := by
      rw [hq32, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt; simp [UScalarTy.numBits]; omega
    rw [hw1]
    simp [hI, List.range_succ, hc, hq]
  · rintro it w e hI
    dsimp only
    simp only [packed.program.Packed.take_loop.body, e, bind_tc_ok]
    exact ⟨w, rfl, hI⟩

theorem take_spec (c : packed.program.Packed) (count : Usize) (ties : Bool)
    (hb : takeFirst c ties + count.val ≤ takeEnd c ties) (hw : takeEnd c ties < 2 ^ 31)
    (hm : ties = true → c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) + c.layout.cx.val < 2 ^ 31)
    (hz : if ties then c.ties.val + count.val < 2 ^ 31 else c.zeros.val + count.val < 2 ^ 31) (hw0 : 0 < c.layout.width.val) :
    c.take count ties ⦃ r => r.1.val.map (·.val) = (List.range count.val).map (takeFirst c ties + ·) ∧
      r.2 = { c with zeros := if ties then c.zeros else r.2.zeros, ties := if ties then r.2.ties else c.ties } ∧
      (if ties then r.2.ties.val = c.ties.val + count.val else r.2.zeros.val = c.zeros.val + count.val) ⦄ := by
  have ub : (2 : ℕ) ^ 31 ≤ Usize.max := by scalar_tac
  unfold packed.program.Packed.take packed.program.Layout.first_tie packed.program.Layout.first_zero
  have hmt : c.layout.mixing.val + c.layout.tied.val ≤ c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) :=
    Nat.le_mul_of_pos_left _ hw0
  have hwm : c.layout.width.val * c.layout.mixing.val ≤ c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) :=
    Nat.mul_le_mul_left _ (by omega)
  cases ties
  · simp only [takeFirst, takeEnd, Bool.false_eq_true, ↓reduceIte] at hb hw hz ⊢
    step*
    have hfv : first.val = c.layout.width.val * (c.layout.mixing.val + c.layout.tied.val) + c.zeros.val := by
      simp_all
    step with take_loop_spec count first (alloc.vec.Vec.with_capacity U32 count) (by simp [alloc.vec.Vec.with_capacity]) (by omega) as ⟨nums, hnums⟩
    exact ⟨by rw [hnums, hfv], x_post⟩
  · simp only [takeFirst, takeEnd, ↓reduceIte] at hb hw hz ⊢
    have hm := hm rfl
    step*
    have hfv : first.val = c.layout.width.val * c.layout.mixing.val + c.layout.cx.val + c.ties.val := by
      simp_all
    step with take_loop_spec count first (alloc.vec.Vec.with_capacity U32 count) (by simp [alloc.vec.Vec.with_capacity]) (by omega) as ⟨nums, hnums⟩
    exact ⟨by rw [hnums, hfv], x_post⟩
end Refine.MoulinMajorityFull.Packed
