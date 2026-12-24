import Rust.Proof.Code.Lifts

/-! The functions of ct meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified] [Outside] [Contracts]

@[step] theorem ct.Choice.declassify_spec (self : fastfrodo.ct.Choice)  :
    fastfrodo.ct.Choice.declassify self ⦃ r =>
      (r = true ↔ Choice.as_bool self) ⦄ := by
  unfold fastfrodo.ct.Choice.declassify Choice.as_bool
  step*
  all_goals (subst_vars; simp; scalar_tac)

theorem top_cases (a : BitVec 64) : a >>> 63 = 0#64 ∨ a >>> 63 = 1#64 := by bv_omega

@[step] theorem ct.msb_mask_spec (a : Std.U64)  :
    fastfrodo.ct.msb_mask a ⦃ r =>
      r.bv = (if (a.bv >>> 63).toNat = 1 then 0xffffffffffffffff#64 else 0#64) ⦄ := by
  unfold fastfrodo.ct.msb_mask
  step*
  have := top_cases a.bv
  rcases this with h | h <;> simp_all

theorem zero_top (a : BitVec 64) : ((~~~a &&& a - 1#64) >>> 63).toNat = 1 ↔ a.toNat = 0 := by
  have h (x : BitVec 64) : (x >>> 63).toNat = 1 ↔ x.msb = true := by
    rw [BitVec.msb_eq_decide]; simp only [decide_eq_true_eq]; bv_omega
  rw [h, BitVec.msb_and, BitVec.msb_not, BitVec.msb_eq_decide, BitVec.msb_eq_decide]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  bv_omega

@[step] theorem ct.zero_mask_spec (a : Std.U64)  :
    fastfrodo.ct.zero_mask a ⦃ r =>
      r.bv = (if a.val = 0 then 0xffffffffffffffff#64 else 0#64) ⦄ := by
  unfold fastfrodo.ct.zero_mask
  step*
  have := zero_top a.bv
  simp_all

@[step] theorem ct.is_zero_u64_spec (a : Std.U64)  :
    fastfrodo.ct.is_zero_u64 a ⦃ r =>
      (Choice.as_bool r ↔ a.val = 0) ⦄ := by
  unfold fastfrodo.ct.is_zero_u64 Choice.as_bool
  step*
  subst_vars
  have : i1.val = i1.bv.toNat := rfl
  rw [this, i_post]
  split <;> simp [*]

@[step] theorem ct.fold_diff_spec (acc : Std.U8) (a : Std.U8) (b : Std.U8)  :
    fastfrodo.ct.fold_diff acc a b ⦃ r =>
      (r.val = 0 ↔ acc.val = 0 ∧ a.val = b.val) ⦄ := by
  unfold fastfrodo.ct.fold_diff
  step*
  have h (x : Std.U8) : x.val = 0 ↔ x.bv = 0#8 := ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩
  have h' : a.val = b.val ↔ a.bv = b.bv := ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩
  rw [h, h, h']
  simp_all

@[step] theorem ct.bytes_eq_loop_spec (a same : Aeneas.Std.Slice Std.U8) (n : Std.Usize) (acc : Std.U8) (i : Std.Usize)
    (h1 : a.length = n.val) (h2 : same.length = n.val) (h3 : i.val ≤ n.val)
    (h4 : acc.val = 0 ↔ ∀ t : Int, 0 ≤ t ∧ t < i.val → Seq.index (by8 a.val) t = Seq.index (by8 same.val) t) :
    fastfrodo.ct.bytes_eq_loop a n same acc i ⦃ r =>
      r.val = 0 ↔ ∀ t : Int, 0 ≤ t ∧ t < n.val → Seq.index (by8 a.val) t = Seq.index (by8 same.val) t ⦄ := by
  unfold fastfrodo.ct.bytes_eq_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => n.val - i.val)
    (inv := fun (acc, i) => i.val ≤ n.val ∧
      (acc.val = 0 ↔ ∀ t : Int, 0 ≤ t ∧ t < i.val → Seq.index (by8 a.val) t = Seq.index (by8 same.val) t)) _ _ _ _ ⟨h3, h4⟩
  rintro ⟨acc, i⟩ ⟨h3, h4⟩
  unfold fastfrodo.ct.bytes_eq_loop.body
  step*
  · have e1 := index_by8 a.val i.val (by scalar_tac)
    have e2 := index_by8 same.val i.val (by scalar_tac)
    have h' : i1.val = i2.val ↔ i1.bv = i2.bv := ⟨fun h => BitVec.eq_of_toNat_eq h, fun h => congrArg BitVec.toNat h⟩
    refine ⟨by scalar_tac, ?_, by scalar_tac⟩
    rw [acc1_post, h4, h', i1_post, i2_post, ← e1, ← e2]
    grind

@[step] theorem ct.bytes_eq_spec (a : Aeneas.Std.Slice Std.U8) (b : Aeneas.Std.Slice Std.U8)  :
    fastfrodo.ct.bytes_eq a b ⦃ r =>
      (Choice.as_bool r ↔ (by8 a.val) = (by8 b.val)) ⦄ := by
  unfold fastfrodo.ct.bytes_eq
  simp only []
  split
  · simp only [WP.spec_ok, Choice.as_bool]
    have : by8 a.val ≠ by8 b.val := fun h => by have := congrArg Seq.len h; scalar_tac
    simp [this]
  · step*
    have : same.val = b.val := by simp_all [List.slice]
    rw [r_post, ← this, i1_post, acc_post]
    constructor
    · intro h; apply Seq.ext <;> grind
    · intro h; grind

@[step] theorem wrapping_neg_spec (x : Std.U64) :
    fastfrodo.core.num.U64.wrapping_neg x ⦃ r => r.bv = 0#64 - x.bv ⦄ := by
  simp [fastfrodo.core.num.U64.wrapping_neg]

@[step] theorem ct.Choice.from_bool_spec (b : Bool) :
    fastfrodo.ct.Choice.from_bool b ⦃ r => (Choice.as_bool r ↔ b = true) ⦄ := by
  unfold fastfrodo.ct.Choice.from_bool Choice.as_bool
  step*
  subst_vars
  have : i2.val = i2.bv.toNat := rfl
  rw [this]
  cases b <;> simp_all

@[step] theorem ct.Choice.bitor_assign_spec (x y : fastfrodo.ct.Choice) :
    fastfrodo.ct.Choice.Insts.CoreOpsBitBitOrAssignChoice.bitor_assign x y ⦃ r =>
      (Choice.as_bool r ↔ Choice.as_bool x ∨ Choice.as_bool y) ⦄ := by
  unfold fastfrodo.ct.Choice.Insts.CoreOpsBitBitOrAssignChoice.bitor_assign Choice.as_bool
  step*

end FrodoAsm.Verus.Kem
