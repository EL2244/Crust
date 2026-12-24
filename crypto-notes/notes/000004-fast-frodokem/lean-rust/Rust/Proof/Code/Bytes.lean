import Rust.Proof.Steps

/-! The functions of bytes meet their Verus contracts. -/

set_option linter.unusedVariables false

open Aeneas Aeneas.Std Result

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

/-- A list with a window written. -/
theorem index_window (l w m : List Std.U8) (a n : Nat) (hn : w.length = n) (h : a + n ≤ l.length)
    (hm : m = l.take a ++ (w ++ (l.drop a).drop n)) :
    m.length = l.length ∧
    (∀ j : Int, a ≤ j → j < a + n → Seq.index (by8 m) j = Seq.index (by8 w) (j - a)) ∧
    (∀ j : Int, 0 ≤ j → j < l.length → ¬(a ≤ j ∧ j < a + n) → Seq.index (by8 m) j = Seq.index (by8 l) j) := by
  subst hm hn
  refine ⟨by simp; omega, ?_⟩
  rw [List.drop_drop, by8_append, by8_append, by8_take _ (by omega), by8_drop _ (by omega)]
  constructor <;> grind

@[step] theorem bytes.clear_spec (dst : Aeneas.Std.Slice Std.U8)  :
    fastfrodo.bytes.clear dst ⦃ dst' =>
      Seq.len (by8 dst'.val) = Seq.len (by8 dst.val) ∧
      (∀ (k : Int), 0 ≤ k ∧ k < (Seq.len (by8 dst.val) : Int) → Seq.index (by8 dst'.val) k = 0#8) ⦄ := by
  unfold fastfrodo.bytes.clear fastfrodo.bytes.clear_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => dst.length - i.val)
    (inv := fun (w, i) => w.length = dst.length ∧ i.val ≤ dst.length ∧
      ∀ k : Int, 0 ≤ k ∧ k < i.val → Seq.index (by8 w.val) k = 0#8) _ _ _ _ ⟨rfl, by simp, by simp⟩
  rintro ⟨w, i⟩ ⟨h1, h2, h3⟩
  unfold fastfrodo.bytes.clear_loop.body
  obtain ⟨z, hz, e⟩ : ∃ z : Std.U8, z.bv = 0#8 ∧ 0#u8 = z := ⟨_, rfl, rfl⟩
  rw [e]; clear e
  step*
  all_goals grind

@[step] theorem bytes.copy_at_loop_spec (src window : Aeneas.Std.Slice Std.U8) (i : Std.Usize)
    (h1 : window.length = src.length) (h2 : i.val ≤ src.length)
    (h3 : ∀ k : Int, 0 ≤ k ∧ k < i.val → Seq.index (by8 window.val) k = Seq.index (by8 src.val) k) :
    fastfrodo.bytes.copy_at_loop src window i ⦃ w => by8 w.val = by8 src.val ⦄ := by
  unfold fastfrodo.bytes.copy_at_loop
  apply loop.spec_decr_nat (measure := fun (_, i) => src.length - i.val)
    (inv := fun (w, i) => w.length = src.length ∧ i.val ≤ src.length ∧
      ∀ k : Int, 0 ≤ k ∧ k < i.val → Seq.index (by8 w.val) k = Seq.index (by8 src.val) k) _ _ _ _ ⟨h1, h2, h3⟩
  rintro ⟨w, i⟩ ⟨h1, h2, h3⟩
  unfold fastfrodo.bytes.copy_at_loop.body
  step*
  · grind
  · apply Seq.ext <;> grind

@[step] theorem bytes.copy_at_spec (dst : Aeneas.Std.Slice Std.U8) (to_ : Std.Usize) (src : Aeneas.Std.Slice Std.U8)
    (h1 : (to_.val : Int) + (Seq.len (by8 src.val) : Int) ≤ (Seq.len (by8 dst.val) : Int)) :
    fastfrodo.bytes.copy_at dst to_ src ⦃ dst' =>
      Seq.len (by8 dst'.val) = Seq.len (by8 dst.val) ∧
      (by8 dst'.val) = Seq.add (Seq.add (Seq.take (by8 dst.val) (to_.val : Int)) (by8 src.val)) (Seq.skip (by8 dst.val) ((to_.val : Int) + (Seq.len (by8 src.val) : Int))) ⦄ := by
  unfold fastfrodo.bytes.copy_at
  simp only [len_by8] at h1
  have h0 : src.len.val ≤ dst.length - to_.val := by scalar_tac
  step*
  have hl := congrArg Seq.len window1_post
  simp only [len_by8] at hl
  obtain ⟨e1, l1⟩ := window_post4 window1 s1 (by scalar_tac) (by scalar_tac)
  obtain ⟨e2, l2⟩ := s_post4 s _ s_post (l1.trans s_post1)
  rw [e2, e1, by8_inj window1_post, s_post2, window_post3, s_post3, List.drop_drop, ← List.append_assoc]
  rw [by8_append, by8_append, by8_take _ (by omega), by8_drop _ (by scalar_tac)]
  simp only [Aeneas.Std.Slice.len_val, Aeneas.Std.Slice.length, len_by8, Nat.cast_add, and_true]
  clear * - h1
  grind

end FrodoAsm.Verus.Kem
