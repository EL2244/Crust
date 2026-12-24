import Ml87.Pingo.Proof.Base.Small.Sound
import Ml87.Pingo.Proof.Size.Tail
import Ml87.Pingo.Proof.Size.Rows0
import Ml87.Pingo.Proof.Size.Rows1
import Ml87.Pingo.Proof.Size.Rows2
import Ml87.Pingo.Proof.Size.Rows3
/-! # The size of `Z` and of the tail on the 28 rows -/
set_option exponentiation.threshold 700
noncomputable section
namespace Ml87.Pingo.Proof
open _root_.Pingo _root_.Pingo.Scores _root_.Pingo.Room.Size Ml87.Pingo.Size
open scoped ENNReal

lemma rows_checked : ∀ x ∈ rows, ∃ A m, check x.1 27800 A m = true := by
  intro x hx
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨_, _, row0⟩, ⟨_, _, row1⟩, ⟨_, _, row2⟩, ⟨_, _, row3⟩, ⟨_, _, row4⟩, ⟨_, _, row5⟩, ⟨_, _, row6⟩, 
    ⟨_, _, row7⟩, ⟨_, _, row8⟩, ⟨_, _, row9⟩, ⟨_, _, row10⟩, ⟨_, _, row11⟩, ⟨_, _, row12⟩, ⟨_, _, row13⟩, 
    ⟨_, _, row14⟩, ⟨_, _, row15⟩, ⟨_, _, row16⟩, ⟨_, _, row17⟩, ⟨_, _, row18⟩, ⟨_, _, row19⟩, ⟨_, _, row20⟩, 
    ⟨_, _, row21⟩, ⟨_, _, row22⟩, ⟨_, _, row23⟩, ⟨_, _, row24⟩, ⟨_, _, row25⟩, ⟨_, _, row26⟩, ⟨_, _, row27⟩]

theorem rowLack : RowLack := by
  intro x hx
  obtain ⟨A, m, h⟩ := rows_checked x hx
  have s := check_sound h
  have a := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) s
  have l : (x.1.active : ℝ) ≤ 17 := by exact_mod_cast (show ∀ x ∈ rows, x.1.active ≤ 17 by decide) x hx
  refine ⟨fun e => ?_, ?_⟩
  · rw [e, ENNReal.top_mul (by simp)] at s
    exact ENNReal.natCast_ne_top _ (top_le_iff.1 s)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at a
  push_cast at a
  rw [rowZ]
  norm_num at a ⊢
  linarith

theorem rowTail : RowTail := by
  intro x hx
  have t := tail_le (tail_rows x hx)
  have a := ENNReal.toReal_mono (by finiteness) t
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at a
  refine ⟨ne_top_of_le_ne_top (by finiteness) t, ?_, fun n => ?_⟩ <;> rw [Scores.rowTail]
  · split_ifs at a <;> norm_num at a ⊢ <;> linarith
  · rw [if_neg n] at a; norm_num at a ⊢; linarith

end Ml87.Pingo.Proof
