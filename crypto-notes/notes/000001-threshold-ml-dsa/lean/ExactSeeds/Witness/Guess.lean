import ExactSeeds.Statement.Values
import Common.Tools.Rounding
/-! # Controls on one coefficient: near places and the side of a failure move with the key

The shift `e` is a coefficient of `c s₁` or `c s₂`. A value that passes shows `z = y + e` or `u = κ + e` at a release, and the
counts of these values do not read `e`. Together with the kind of the place they do, and so does the side of a failure. -/
noncomputable section
namespace ExactSeeds.Witness
open Classical Finset Common
namespace OnGuess
end OnGuess
open OnGuess

theorem OnGuess.table_iff {x : ℤ} (h : |x| ≤ 708) : Table (x : Fp) ↔ |x| ≤ 196 := by
  have e : (((x : Fp) + 196).val : ℤ) = (x + 196) % 1021 := by
    have := ZMod.val_intCast (n := 1021) (x + 196)
    simpa using this
  rw [Table, abs_le] at *
  omega

theorem OnGuess.refused_iff {k : Kind} {a e : ℤ} (he : |e| ≤ 196) (hl : k = .live → |a| ≤ 512) :
    Refused (leakAt k a e) ↔ k = .lone ∨ (k = .live ∧ |a + e| ≤ 196) := by
  refine or_congr_right (and_congr_right fun h => ?_)
  have := hl h
  rw [leakAt, if_pos (show k = .live from h)]
  exact table_iff (by rw [abs_le] at *; omega)

theorem OnGuess.refusedY {y e : ℤ} (he : |e| ≤ 196) : Refused (leakAt (kindY y) (distY y) e) ↔ |distY y + e| ≤ 196 := by
  rw [refused_iff he (by unfold kindY; split_ifs <;> simp [abs_le]; omega)]
  unfold kindY
  simp only [abs_le] at *
  split_ifs <;> simp <;> omega

theorem OnGuess.nearY {y : ℤ} : kindY y ≠ .far ↔ -511 ≤ distY y ∧ distY y ≤ 512 := by
  unfold kindY
  split_ifs <;> simp <;> omega

theorem OnGuess.card_of_iff {S : Finset ℤ} {P : ℤ → Prop} {_ : DecidablePred P} {a b : ℤ} (h : ∀ y, y ∈ S ∧ P y ↔ a ≤ y ∧ y ≤ b) (hab : a ≤ b + 1) :
    (#{y ∈ S | P y} : ℤ) = b + 1 - a := by
  rw [show ({y ∈ S | P y} : Finset ℤ) = Icc a b from Finset.ext fun y => by rw [mem_filter, mem_Icc, h], Int.card_Icc]
  omega

/-- Among the values of a coefficient of the nonce that pass, as many give a positive response under each shift. -/
theorem positive_still (e : ℤ) (he : |e| ≤ 196) :
    (#{y ∈ Icc (-524287 : ℤ) 524288 | ¬ Refused (leakAt (kindY y) (distY y) e) ∧ 0 < y + e} : ℤ) = 524091 := by
  refine (card_of_iff (a := 1 - e) (b := 524091 - e) (fun y => ?_) (by omega)).trans (by omega)
  rw [refusedY he, mem_Icc, distY]
  simp only [abs_le] at *
  split_ifs <;> omega
/-- Control for the nonce: among the values that pass and give a positive response, `315 - e` are near. So a release that showed
which places are near would show the shift in the mean. -/
theorem near_moves (e : ℤ) (he : |e| ≤ 196) :
    (#{y ∈ Icc (-524287 : ℤ) 524288 | ¬ Refused (leakAt (kindY y) (distY y) e) ∧ 0 < y + e ∧ kindY y ≠ .far} : ℤ) = 315 - e := by
  refine (card_of_iff (a := 523777) (b := 524091 - e) (fun y => ?_) (by rw [abs_le] at he; omega)).trans (by omega)
  rw [refusedY he, nearY, mem_Icc, distY]
  simp only [abs_le] at *
  split_ifs <;> omega
/-- Control for the nonce: `197 + e` values are refused on the high side, and `196 - e` on the low side. -/
theorem side_moves (e : ℤ) (he : |e| ≤ 196) :
    (#{y ∈ Icc (-524287 : ℤ) 524288 | Refused (leakAt (kindY y) (distY y) e) ∧ 0 < y} : ℤ) = 197 + e ∧
    (#{y ∈ Icc (-524287 : ℤ) 524288 | Refused (leakAt (kindY y) (distY y) e) ∧ y ≤ 0} : ℤ) = 196 - e := by
  refine ⟨(card_of_iff (a := 524092 - e) (b := 524288) (fun y => ?_) (by rw [abs_le] at he; omega)).trans (by omega),
    (card_of_iff (a := -524287) (b := -524092 - e) (fun y => ?_) (by rw [abs_le] at he; omega)).trans (by omega)⟩ <;>
  · rw [refusedY he, mem_Icc, distY]
    simp only [abs_le] at *
    split_ifs <;> omega

/-! ## The low part -/

theorem OnGuess.both_range (w : Fq) : -1 ≤ both w ∧ both w ≤ 8380415 := by
  have := ZMod.val_lt ((4190208 : Fq) - 16 * w)
  simp only [both, q] at *
  split_ifs <;> omega
theorem OnGuess.both_cast (w : Fq) : (both w : Fq) = 4190208 - 16 * w := by
  simp only [both]
  split_ifs with h
  · have := congrArg (Int.cast : ℤ → Fq) h
    rw [Int.cast_natCast, ZMod.natCast_zmod_val] at this
    rw [this]; decide
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
theorem OnGuess.top_val (w : Fq) : ((top w).val : ℤ) = both w % 16 := ZMod.val_intCast _

/-- In each cell `κ` takes each value of `[0, G)` once. -/
theorem OnGuess.card_cell (α : ZMod 16) (P : ℤ → Prop) :
    #{w : Fq | top w = α ∧ 0 ≤ kappa w ∧ P (kappa w)} = #{x ∈ Icc (0 : ℤ) 523775 | P x} := by
  have hα := ZMod.val_lt α
  refine card_bij (fun w _ => kappa w) (fun w hw => ?_) (fun w hw w' hw' h => ?_) fun x hx => ?_
  · obtain ⟨-, h1, h2⟩ := (mem_filter.1 hw).2
    have := both_range w
    exact mem_filter.2 ⟨mem_Icc.2 ⟨h1, by unfold kappa; omega⟩, h2⟩
  · have t := top_val w; have t' := top_val w'
    rw [(mem_filter.1 hw).2.1] at t; rw [(mem_filter.1 hw').2.1] at t'
    have e : both w = both w' := by unfold kappa at h; omega
    have c := both_cast w
    rw [e, both_cast] at c
    have i : (16 : Fq) * -523776 = 1 := by decide
    linear_combination (-523776) * c + (w' - w) * i
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    rw [mem_Icc] at h1
    have i : (16 : Fq) * -523776 = 1 := by decide
    let w : Fq := -523776 * (4190208 - ((16 * x + α.val : ℤ) : Fq))
    have v : (((4190208 : Fq) - 16 * w).val : ℤ) = 16 * x + α.val :=
      val_of_int (by simp only [w]; linear_combination (((16 * x + α.val : ℤ) : Fq) - 4190208) * i) (by omega) (by omega)
    have b : both w = 16 * x + α.val := by simp only [both, v, q]; rw [if_neg (by omega)]
    have k : kappa w = x := by rw [kappa, b]; omega
    refine ⟨w, mem_filter.2 ⟨mem_univ _, ZMod.val_injective 16 ?_, by omega, k ▸ h2⟩, k⟩
    have := top_val w
    omega

theorem OnGuess.lone_iff (w : Fq) : both w = -1 ↔ kappa w < 0 := by have := both_range w; unfold kappa; omega
theorem OnGuess.refusedW {w : Fq} {e : ℤ} (he : |e| ≤ 196) :
    Refused (leakAt (kindW w) (distW w) e) ↔ kappa w < 0 ∨ |distW w + e| ≤ 196 := by
  rw [refused_iff he (by unfold kindW; split_ifs <;> simp [abs_le]; omega), kindW]
  simp only [abs_le, lone_iff] at *
  split_ifs <;> simp [*] <;> omega
theorem OnGuess.nearW {w : Fq} : kindW w ≠ .far ↔ kappa w < 0 ∨ (-512 ≤ distW w ∧ distW w ≤ 511) := by
  rw [kindW]
  simp only [lone_iff]
  split_ifs <;> simp [*] <;> omega

theorem OnGuess.card_low (α : ZMod 16) {P : Fq → Prop} {_ : DecidablePred fun w => top w = α ∧ P w} {a b : ℤ} (h : ∀ w, P w ↔ a ≤ kappa w ∧ kappa w ≤ b) (ha : 0 ≤ a)
    (hab : a ≤ b + 1) (hb : b ≤ 523775) : (#{w : Fq | top w = α ∧ P w} : ℤ) = b + 1 - a := by
  rw [← card_of_iff (S := Icc 0 523775) (P := fun x => a ≤ x ∧ x ≤ b) (fun y => by rw [mem_Icc]; omega) hab, ← card_cell α]
  refine congrArg (fun s : Finset Fq => (#s : ℤ)) (Finset.ext fun w => ?_)
  simp only [mem_filter, mem_univ, true_and, h]
  exact and_congr_right fun _ => by omega

/-- In each cell of the low part, as many of the values that pass give `u = κ + e` in the upper half under each shift. -/
theorem upper_still (α : ZMod 16) (e : ℤ) (he : |e| ≤ 196) :
    (#{w : Fq | top w = α ∧ ¬ Refused (leakAt (kindW w) (distW w) e) ∧ G / 2 ≤ kappa w + e} : ℤ) = 261692 := by
  refine (card_low α (a := 261888 - e) (b := 523579 - e) (fun w => ?_) ?_ ?_ ?_).trans (by omega)
  · have := both_range w
    have k : kappa w ≤ 523775 := by unfold kappa; omega
    rw [refusedW he, distW]
    simp only [abs_le, G] at *
    split_ifs <;> omega
  all_goals rw [abs_le] at he; omega
/-- Control for the low part: in each cell, among the values that pass with `u` in the upper half, `316 - e` are near. -/
theorem near_moves_low (α : ZMod 16) (e : ℤ) (he : |e| ≤ 196) :
    (#{w : Fq | top w = α ∧ ¬ Refused (leakAt (kindW w) (distW w) e) ∧ G / 2 ≤ kappa w + e ∧ kindW w ≠ .far} : ℤ) =
      316 - e := by
  refine (card_low α (a := 523264) (b := 523579 - e) (fun w => ?_) ?_ ?_ ?_).trans (by omega)
  · have := both_range w
    have k : kappa w ≤ 523775 := by unfold kappa; omega
    rw [refusedW he, nearW, distW]
    simp only [abs_le, G] at *
    split_ifs <;> omega
  all_goals rw [abs_le] at he; omega
/-- Control for the low part: in each cell `196 + e` values are refused at the upper end. -/
theorem side_moves_low (α : ZMod 16) (e : ℤ) (he : |e| ≤ 196) :
    (#{w : Fq | top w = α ∧ Refused (leakAt (kindW w) (distW w) e) ∧ G / 2 ≤ kappa w} : ℤ) = 196 + e := by
  refine (card_low α (a := 523580 - e) (b := 523775) (fun w => ?_) ?_ ?_ le_rfl).trans (by omega)
  · have := both_range w
    have k : kappa w ≤ 523775 := by unfold kappa; omega
    rw [refusedW he, distW]
    simp only [abs_le, G] at *
    split_ifs <;> omega
  all_goals rw [abs_le] at he; omega
end ExactSeeds.Witness
