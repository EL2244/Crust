import Refine.Glaze.Proof.Game.Laws.Words
/-! # The series of the code are the printed ones -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical
open Mldsa (read)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
set_option maxRecDepth 100000

theorem tabK : ints tables.KEEP.val = Spec.keepTable := by unfold tables.KEEP; decide +kernel
theorem tabL : ints tables.LOG2.val = Spec.logTable := by unfold tables.LOG2; decide +kernel
theorem tabN : tables.NORMAL.val.map (fun r => ints r.val) = Spec.normalTail := by unfold tables.NORMAL; decide +kernel
theorem tabA : tables.RADIUS_LOW.val.map (fun r => ints r.val) = Spec.lowTail := by unfold tables.RADIUS_LOW; decide +kernel
theorem tabB : tables.RADIUS_HIGH.val.map (fun r => ints r.val) = Spec.highTail := by unfold tables.RADIUS_HIGH; decide +kernel
theorem inv_same (rows : Std.Array (Std.Array I128 32#usize) 7#usize) (p : ℕ) (h : 2 ^ 64 ≤ p) :
    Normal.invert rows p = Spec.invert (rows.val.map fun r => ints r.val) p := by
  have l : rows.val.length = 7 := rows.property
  have a : 64 ≤ Nat.log 2 p := Nat.le_log_of_pow_le (by norm_num) h
  have h : Nat.log 2 (191 - Nat.log 2 p) < 7 := by
    rcases Nat.eq_zero_or_pos (191 - Nat.log 2 p) with z | z
    · rw [z]; simp
    · exact Nat.log_lt_of_lt_pow z.ne' (by omega)
  simp only [Normal.invert, Spec.invert, Normal.locate, tabL]
  rw [List.getD_eq_getElem _ _ (by simpa [l] using h), List.getElem_map, getElem!_pos _ _ (by omega)]
  rfl
theorem levels : ∀ s < 63, 2 ^ 114 ≤ Normal.level s ∧ Normal.level s ≤ Normal.level (s + 1) ∧ Normal.level (s + 1) + 2 ^ 114 ≤ 2 ^ 192 := by
  decide +kernel

theorem sameSeries : SameSeries := fun t => by
  refine ⟨fun x c => ?_, fun s hs u => ?_, by funext c v; simp only [series, tabK]; rfl⟩
  · have c' : 2 ^ 96 ≤ x.val % 2 ^ 191 := c
    have n : number (le 24 x.val) = x.val := number_word (x.isLt.trans_eq (by norm_num))
    have : Normal.standard (opening (le 24 x.val)) 0 = some (Spec.normal x, 0 + 24) := by
      refine firstKept_first ?_
      rw [read_opening _ (by simp)]
      simp only [n]
      rw [if_neg (by omega), inv_same _ _ (by omega), tabN, Spec.normal]
      split <;> simp [Spec.nearestUp, roundedUp]
    simp only [series, this]; rfl
  · have w := wide_bytes u.isLt []
    rw [List.append_nil] at w
    obtain ⟨a, b, c⟩ := levels s hs
    have hu := u.isLt
    have top : (u.val * (Normal.level (s + 1) - Normal.level s) + (2 ^ 128 - 1)) / 2 ^ 128 ≤ Normal.level (s + 1) - Normal.level s := by
      generalize Normal.level (s + 1) - Normal.level s = d
      refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by norm_num)).2 ?_)
      have := Nat.mul_le_mul_right d hu.le
      rw [Nat.succ_mul, mul_comm d]
      omega
    show Normal.radius s (opening (wideBytes u)) 0 = _
    unfold Normal.radius
    rw [read_opening _ (by simp [wideBytes]), w]
    dsimp only
    rw [inv_same _ _ (by omega), inv_same _ _ (by omega), tabA, tabB]
    rfl

end Refine.Glaze.Play
