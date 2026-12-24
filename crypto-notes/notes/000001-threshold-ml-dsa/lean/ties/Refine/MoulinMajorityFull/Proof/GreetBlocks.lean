import Refine.MoulinMajorityFull.Proof.LinkIs
open Common
noncomputable section
namespace Refine.MoulinMajorityFull

theorem set_block {α : Type} (keys key : List α) (i w : ℕ) (hk : key.length = w) (hl : i + w ≤ keys.length) :
    keys.setSlice! i ((keys.drop i).setSlice! 0 key) = keys.take i ++ key ++ keys.drop (i + w) := by
  have h1 : (keys.drop i).setSlice! 0 key = key ++ keys.drop (i + w) := by
    simp only [List.setSlice!, List.take_zero, List.nil_append, List.length_drop, Nat.sub_zero, zero_add, List.drop_drop, hk]
    rw [Nat.min_eq_left (by omega), List.take_of_length_le (le_of_eq hk)]
  rw [h1]
  have hX : (key ++ keys.drop (i + w)).length = keys.length - i := by simp [hk]; omega
  simp only [List.setSlice!, hX, Nat.min_self]
  rw [List.take_of_length_le (le_of_eq hX), show i + (keys.length - i) = keys.length by omega,
    List.drop_of_length_le le_rfl, List.append_nil, List.append_assoc]
theorem getElem?_block {α : Type} (l : List α) (w q n : ℕ) :
    ((l.drop (w * q)).take w)[n]? = if n < w then l[w * q + n]? else none := by
  rw [List.getElem?_take, List.getElem?_drop]
theorem getElem?_set {α : Type} (keys key : List α) (a w m : ℕ) (hk : key.length = w) (hl : a + w ≤ keys.length) :
    (keys.take a ++ key ++ keys.drop (a + w))[m]? = if m < a then keys[m]? else if m < a + w then key[m - a]? else keys[m]? := by
  have hA : (keys.take a).length = a := by simp; omega
  rw [List.append_assoc]
  by_cases h1 : m < a
  · rw [if_pos h1, List.getElem?_append_left (by rw [hA]; exact h1), List.getElem?_take, if_pos h1]
  · rw [if_neg h1, List.getElem?_append_right (by rw [hA]; omega), hA]
    by_cases h2 : m < a + w
    · rw [if_pos h2, List.getElem?_append_left (by rw [hk]; omega)]
    · rw [if_neg h2, List.getElem?_append_right (by rw [hk]; omega), List.getElem?_drop, hk]
      congr 1; omega
theorem blockAt_set (w j q : ℕ) (keys key : Bytes) (hk : key.length = w) (hl : w * (j + 1) ≤ keys.length) :
    blockAt w q (keys.take (w * j) ++ key ++ keys.drop (w * j + w)) = if q = j then key else blockAt w q keys := by
  have hl' : w * j + w ≤ keys.length := by rw [Nat.mul_succ] at hl; exact hl
  rcases lt_trichotomy q j with h | rfl | h
  · rw [if_neg (show ¬ q = j by omega)]
    have : w * q + w ≤ w * j := by nlinarith [Nat.mul_le_mul_left w (show q + 1 ≤ j by omega)]
    apply List.ext_getElem?; intro n
    unfold blockAt
    rw [getElem?_block, getElem?_set keys key (w * j) w _ hk hl', getElem?_block]
    split_ifs <;> first | rfl | omega
  · rw [if_pos rfl]
    apply List.ext_getElem?; intro n
    unfold blockAt
    rw [getElem?_block, getElem?_set keys key (w * q) w _ hk hl']
    by_cases hn : n < w
    · rw [if_pos hn, if_neg (by omega), if_pos (by omega)]; congr 1; omega
    · rw [if_neg hn, List.getElem?_eq_none (by omega)]
  · rw [if_neg (show ¬ q = j by omega)]
    have : w * j + w ≤ w * q := by nlinarith [Nat.mul_le_mul_left w (show j + 1 ≤ q by omega)]
    apply List.ext_getElem?; intro n
    unfold blockAt
    rw [getElem?_block, getElem?_set keys key (w * j) w _ hk hl', getElem?_block]
    split_ifs <;> first | rfl | omega

end Refine.MoulinMajorityFull
