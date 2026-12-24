import SelfTarget.Terms
import Oracle.RunOut
import Model.Smooth.Widths2
/-! Sizes and chances. -/
namespace Threshold.Target
open Skel Skel.Q Classical Quant
open Cnt (Key Str)
open E2E (Y Env Mat Sb Sol unifT matLaw flatT)
open MM (univ card)
open Fields (Fq)

attribute [local irreducible] List.finRange

theorem chal_eq (xa) (sb : Sb) (y : Y) : Env.chal ⟨xa, sb⟩ y = chal (sb (cut y)) := by
  have e : (fun i : Fin 48 => Fin.ofNat 256 (((E2E.bytesOf y).take 48).getD i 0)) = cut y := funext fun i => by
    have := i.isLt
    refine Fin.ext ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt this, ← List.getD_eq_getElem?_getD,
      E2E.PF.bytesOf_getD y (Nat.lt_of_lt_of_le this (by decide))]
    exact Nat.mod_eq_of_lt (Fin.isLt _)
  unfold Env.chal Env.sib
  dsimp only
  rw [e]
  rfl
theorem out_rare : (unifT Str).Pr (fun s => decide (¬ Fills s)) ≤ 1 / 2 ^ 400 := by
  refine Rat.le_trans (le_of_eq' ?_) Orc.ball_short_le
  unfold Dist.Pr
  rw [← Orc.unifT_bytes]
  exact Dist.E_congr _ fun s => congrArg ind (decide_eq_decide.2 Nat.not_le)
/-- The words of length n with w entries that are not 0. -/
def words : Nat → Nat → List (List (Fin 3))
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | n + 1, 0 => (words n 0).map (0 :: ·)
  | n + 1, w + 1 => (words n (w + 1)).map (0 :: ·) ++ ((words n w).map (1 :: ·) ++ (words n w).map (2 :: ·))
theorem mem_words (l : List (Fin 3)) : l ∈ words l.length (l.countP (· ≠ 0)) := by
  induction l with
  | nil => exact List.mem_cons_self
  | cons a l ih =>
    have : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
    rw [List.length_cons, List.countP_cons]
    generalize l.countP (· ≠ 0) = w at ih
    rcases this with rfl | rfl | rfl
    · cases w with
      | zero => exact List.mem_map.2 ⟨l, ih, rfl⟩
      | succ w => exact List.mem_append_left _ (List.mem_map.2 ⟨l, ih, rfl⟩)
    · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨l, ih, rfl⟩))
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨l, ih, rfl⟩))
theorem length_words (n w : Nat) : (words n w).length = Sm.choose n w * 2 ^ w := by
  induction n generalizing w with
  | zero => cases w <;> simp [words, Sm.choose]
  | succ n ih =>
    cases w with
    | zero => simp [words, ih, Sm.choose_zero]
    | succ w =>
      simp only [words, List.length_append, List.length_map, ih, Sm.choose_succ, Nat.pow_succ, Nat.add_mul, ← Nat.mul_assoc]
      omega
theorem card_le (n w : Nat) [MM.FinT {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w}] :
    card {c : Fin n → Fin 3 // (List.finRange n).countP (c · ≠ 0) = w} ≤ Sm.choose n w * 2 ^ w := by
  rw [← MM.cnt_true, ← length_words, ← List.length_map fun (l : List (Fin 3)) (j : Fin n) => l.getD j 0]
  refine Nat.le_trans (MM.cnt_le_of_inj (q := fun c => (List.finRange n).countP (c · ≠ 0) = w) (·.1) (fun c _ => c.2)
    fun a b _ _ e => Subtype.ext e) (MM.cnt_le_of_list _ fun c h => List.mem_map.2 ⟨(List.finRange n).map c, ?_, ?_⟩)
  · have := mem_words ((List.finRange n).map c)
    rw [List.length_map, List.length_finRange, List.countP_map] at this
    exact h ▸ this
  · funext j
    simp
theorem card_ball : card Ball ≤ 2 ^ 226 :=
  Nat.le_trans (card_le 256 49) (by rw [← Sm.W.cF_eq]; decide +kernel)
theorem card_bytes (n : Nat) : card (Fin n → Fin 256) = 256 ^ n := by rw [MM.card_fun, MM.card_fin, MM.card_fin]
theorem ball_pos : 0 < card Ball := @MM.card_pos _ _ ⟨first⟩
attribute [local irreducible] card
theorem card_key' : card Key = 2 ^ 384 := by rw [card_bytes]; decide +kernel
theorem card_key : (card Key : Rat) = 2 ^ 384 := by rw [card_bytes]; decide +kernel
end Threshold.Target
