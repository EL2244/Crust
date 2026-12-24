import Rust.MoulinMajorityFull.Funs.Params
import Rust.Std.DefaultsSpec
import Rust.Std.SpecFuns
/-! # What a parameter set of params.rs holds

The crate has one parameter set, with the number 32, and it holds the constants of the game's set of that number. -/
open Moulin.Proof
open moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

/-- Entry i of an array of two. -/
def at2 {α : Type} (x : Array α 2#usize) (i : Fin 2) : α := x.val.get ⟨i.val, by have := i.isLt; simp [x.property]; omega⟩
/-- The number of a parameter set of the game. -/
def classNumber : Moulin.Proof.Class → ℕ
  | .c32 => 32
  | .c128 => 128

/-- The code's parameter set c holds the constants of the game's set k: its number, both scales, lifts and caps, both ends
of the window, and the margin. -/
def ClassReads (c : Params) (k : Moulin.Proof.Class) : Prop :=
  c.id.val = classNumber k ∧
  (at2 c.scales 0).val = k.row.sc1 ∧ (at2 c.scales 1).val = k.row.sc2 ∧
  (at2 c.lifts 0).val = k.row.lift1 ∧ (at2 c.lifts 1).val = k.row.lift2 ∧
  (at2 c.caps 0).val = k.row.cap0 ∧ (at2 c.caps 1).val = k.row.cap1 ∧
  (at2 c.window 0).val = k.row.wlo ∧ (at2 c.window 1).val = k.row.whi ∧
  c.margin.val = k.row.near

@[step] theorem class_lift_spec (c : Params) (g : Usize) :
    Params.lift c g ⦃ r => r = if 1280 ≤ g.val then at2 c.lifts 1 else at2 c.lifts 0 ⦄ := by
  unfold Params.lift PART_1
  step*
  all_goals (split_ifs <;> simp_all [at2])

theorem lift_reads {c : Params} {k : Moulin.Proof.Class} (h : ClassReads c k) (g : Usize) :
    Params.lift c g ⦃ r => r.val = if g.val < 1280 then k.row.lift1 else k.row.lift2 ⦄ := by
  obtain ⟨-, -, -, h1, h2, -⟩ := h
  refine spec_mono (class_lift_spec c g) ?_
  rintro r rfl
  split_ifs <;> omega

@[step] theorem class_scale_spec (c : Params) (b : Usize) :
    Params.scale c b ⦃ r => r = if 5 ≤ b.val then at2 c.scales 1 else at2 c.scales 0 ⦄ := by
  unfold Params.scale PART_1
  step*
  all_goals (split_ifs <;> simp_all [at2])

theorem scale_reads {c : Params} {k : Moulin.Proof.Class} (h : ClassReads c k) (b : Usize) :
    Params.scale c b ⦃ r => r.val = if b.val < 5 then (k.row.sc1 : ℤ) else k.row.sc2 ⦄ := by
  obtain ⟨-, h1, h2, -⟩ := h
  refine spec_mono (class_scale_spec c b) ?_
  rintro r rfl
  split_ifs <;> omega

def classOne : Params := PARAM_SETS.val.get ⟨0, by simp⟩
theorem classes_read : ClassReads classOne .c32 := by
  unfold classOne PARAM_SETS
  simp [ClassReads, at2, classNumber, Class.row]

theorem usize_of_u32 {i2 : Usize} {x : U32} (h : i2 = UScalar.cast UScalarTy.Usize x) : i2.val = x.val := by
  rw [h, UScalar.cast_val_eq]; apply Nat.mod_eq_of_lt
  have hx : x.val < 2 ^ 32 := by scalar_tac
  have hb : 32 ≤ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]; rcases System.Platform.numBits_eq with e | e <;> omega
  exact lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hb)

@[step] theorem named_spec (n : Usize) : named n ⦃ r => r = if n.val = 32 then some classOne else none ⦄ := by
  have r0 : classOne.id.val = 32 := classes_read.1
  unfold named named_loop
  refine loop.spec_decr_nat (fun i => 1 - i.val) (fun i => i.val ≤ 1 ∧ (i.val = 1 → n.val ≠ 32)) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro i ⟨hi, hj⟩
  unfold named_loop.body
  step*
  all_goals have hlt : i < s.len := ‹_›
  all_goals have hl : i.val < 1 := by rw [s_post] at hlt; simpa using hlt
  all_goals have h0 : i.val = 0 := by omega
  all_goals have hcv : i2.val = p.id.val := usize_of_u32 i2_post
  all_goals have e : p = classOne := by rw [p_post, classOne]; simp [h0]
  · have heq : i2 = n := ‹_›
    have e1 : p1 = classOne := by rw [p1_post, classOne]; simp [h0]
    rw [e1, if_pos (by rw [← heq, hcv, e, r0])]
  · have hne : ¬ i2 = n := ‹_›
    exact ⟨by omega, fun _ h' => hne (UScalar.eq_of_val_eq (by rw [hcv, e, r0, h'])), by omega⟩
end Refine.MoulinMajorityFull
