import Refine.Ogive.Proof.Session.Base
import Refine.Ogive.Proof.Chain.Tools
/-! # Strings of blocks of 32 bytes -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

/-- v is made of G blocks of 32 bytes, and block g is B g. -/
def Blocks (v : List U8) (G : ℕ) (B : ℕ → Bytes) : Prop := v.length = 32 * G ∧ ∀ g < G, part (bytes v) (32 * g) 32 = B g
omit X in
theorem Blocks.length {v G B} (h : Blocks v G B) {g : ℕ} (hg : g < G) : (B g).length = 32 := by
  rw [← h.2 g hg]; exact part_length _ (by rw [bytes_length, h.1]; omega)
omit X in
theorem Blocks.write {v G B} (h : Blocks v G B) {g : ℕ} (hg : g < G) (w : List U8) (hw : w.length = 32) :
    Blocks (v.take (32 * g) ++ w ++ v.drop (32 * (g + 1))) G (Function.update B g (bytes w)) := by
  have l := h.1
  refine ⟨by simp; omega, fun k hk => ?_⟩
  have lb : (bytes v).length = 32 * G := by rw [bytes_length, l]
  have lw : (bytes w).length = 32 := by rw [bytes_length, hw]
  rw [bytes_append, bytes_append, bytes_take, bytes_drop]
  generalize bytes w = W at lw ⊢
  have h2 := h.2 k hk
  generalize bytes v = V at lb h2 ⊢
  refine List.ext_getElem? fun i => ?_
  by_cases c : k = g
  · subst c
    rw [Function.update_self]
    simp only [part, List.getElem?_take, List.getElem?_drop]
    split_ifs with d
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
      congr 1; simp; omega
    · exact (List.getElem?_eq_none (by omega)).symm
  · rw [Function.update_of_ne c, ← h2]
    simp only [part, List.getElem?_take, List.getElem?_drop]
    split_ifs with d
    · rcases Nat.lt_or_gt_of_ne c with e | e
      · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega), List.getElem?_take, if_pos (by omega)]
      · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
        congr 1; simp; omega
    · rfl
omit X in
theorem Blocks.flat {v G B} (h : Blocks v G B) : bytes v = (List.range G).flatMap B := by
  induction G generalizing v with
  | zero => rw [List.length_eq_zero_iff.1 h.1]; rfl
  | succ n ih =>
    have l := h.1
    have := ih (v := v.take (32 * n)) ⟨by simp; omega, fun g hg => by
      rw [← h.2 g (by omega), bytes_take]
      simp only [part, List.drop_take, List.take_take]
      congr 1; omega⟩
    rw [List.range_succ, List.flatMap_append, ← this, List.flatMap_singleton, ← h.2 n (by omega), part,
      List.take_of_length_le (l := (bytes v).drop _) (by simp; omega), bytes_take, List.take_append_drop]
omit X in
theorem Blocks.zero (G : ℕ) : Blocks (List.replicate (32 * G) 0#u8) G fun _ => zeros 32 :=
  ⟨by simp, fun g hg => by rw [bytes_zeros]; simp only [part, zeros, List.drop_replicate, List.take_replicate]; congr 1; omega⟩
omit X in
theorem Blocks.congr {v G B B'} (h : Blocks v G B) (e : ∀ g < G, B g = B' g) : Blocks v G B' := ⟨h.1, fun g hg => e g hg ▸ h.2 g hg⟩
omit X in
/-- Block g of a vector, to write. -/
theorem block_mut {v : alloc.vec.Vec U8} {G B} (h : Blocks v.val G B) {g : ℕ} (hg : g < G) (a e : Usize) (ha : a.val = 32 * g)
    (he : e.val = 32 * (g + 1)) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨a, e⟩ ⦃ w back => w.val.length = 32 ∧ bytes w.val = B g ∧
      ∀ w' : Slice U8, w'.val.length = 32 → Blocks (back w').val G (Function.update B g (bytes w'.val)) ⦄ := by
  have l := h.1
  refine spec_mono (Chain.window v a e (by omega) (by omega)) ?_
  rintro ⟨w, back⟩ ⟨h1, h2⟩
  have d : e.val - a.val = 32 := by omega
  rw [d] at h1 h2
  refine ⟨by rw [h1]; simp; omega, by rw [h1, ← h.2 g hg, ha, bytes_take, bytes_drop]; rfl, fun w' hw => ?_⟩
  rw [h2 w' hw, ha, he]
  exact h.write hg _ hw
end Refine.Ogive.Sess
