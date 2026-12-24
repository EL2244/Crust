import Rime.Model.Sampler

open scoped BigOperators
open Finset

namespace Rime.Lemmas.Sampler

def round0 : List ℕ → List ℕ
  | [] => []
  | a :: r => (a + a % 2) :: r

lemma ladder_eq_round0 (num den : ℕ) :
    ladder num den = round0 ((List.range (ladderJ num den)).map (levelBits num den)) := by
  unfold ladder
  cases (List.range (ladderJ num den)).map (levelBits num den) <;> rfl

lemma levelBits_mono (num den a l : ℕ) (h : a * den ≤ num) :
    levelBits num den l ≤ levelBits a 1 l := by
  unfold levelBits
  cases ha : (List.range' 4 11).find? (fun m => decide (theta m * (4 ^ l + 2) * 1 ≤ a)) with
  | none =>
    simp only [Option.getD_none]
    cases hn : (List.range' 4 11).find? (fun m => decide (theta m * (4 ^ l + 2) * den ≤ num)) with
    | none => simp
    | some i =>
      rw [List.find?_range'_eq_some] at hn
      simp only [List.mem_range'_1] at hn
      simp only [Option.getD_some]; omega
  | some ms =>
    rw [List.find?_range'_eq_some] at ha
    obtain ⟨ha1, ha2, _⟩ := ha
    simp only [decide_eq_true_eq, mul_one] at ha1
    have hP : theta ms * (4 ^ l + 2) * den ≤ num :=
      le_trans (Nat.mul_le_mul_right den ha1) h
    cases hn : (List.range' 4 11).find? (fun m => decide (theta m * (4 ^ l + 2) * den ≤ num)) with
    | none =>
      rw [List.find?_range'_eq_none] at hn
      simp only [List.mem_range'_1] at ha2
      have := hn ms ha2.1 ha2.2
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact absurd hP this
    | some i =>
      rw [List.find?_range'_eq_some] at hn
      obtain ⟨_, _, hn3⟩ := hn
      simp only [Option.getD_some]
      by_contra hc
      push_neg at hc
      simp only [List.mem_range'_1] at ha2
      have := hn3 ms ha2.1 hc
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at this
      exact this hP

lemma round0_getD (L : List ℕ) (l : ℕ) :
    (round0 L).getD l 0 = if l = 0 then L.getD 0 0 + L.getD 0 0 % 2 else L.getD l 0 := by
  cases L with
  | nil => simp [round0]
  | cons a r =>
    cases l with
    | zero => simp [round0]
    | succ l => simp [round0]

lemma round0_map_le (f g : ℕ → ℕ) (J : ℕ) (h : ∀ i < J, f i ≤ g i) (l : ℕ) (hl : l < J) :
    (round0 ((List.range J).map f)).getD l 0 ≤ (round0 ((List.range J).map g)).getD l 0 := by
  have key : ∀ i < J, ((List.range J).map f).getD i 0 ≤ ((List.range J).map g).getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_map, List.getElem?_range hi]
    simpa using h i hi
  rw [round0_getD, round0_getD]
  split_ifs with h0
  · have := key 0 (by omega); omega
  · exact key l hl

end Rime.Lemmas.Sampler
