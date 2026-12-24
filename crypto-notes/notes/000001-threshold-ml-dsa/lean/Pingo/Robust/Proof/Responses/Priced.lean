import Pingo.Robust.Statement.Responses
import Pingo.Squares.Main
/-! # The price of the entries of a response in Game 5 -/
noncomputable section
namespace Pingo.Robust.Proof
open Finset Common

theorem mem_limits {x : Coin.Row × Limits} (h : x ∈ limits) :
    x.2 = ⟨1020000, 529000, 16, 104⟩ ∨ x.2 = ⟨765000, 434000, 15, 130⟩ ∨ x.2 = ⟨669000, 399000, 15, 103⟩ := by
  simpa using (List.of_mem_zip h).2

namespace Responses
variable {L : Limits} {y : Vec 5 ℤ} {e : Vec 6 ℤ}

theorem squares_nonneg (y : Vec 5 ℤ) (e : Vec 6 ℤ) (h : Fin 11) : 0 ≤ squares y e h := by
  unfold squares; split_ifs <;> positivity

/-- The ten halves cover all coefficients. -/
theorem sum_halves {R : Type} [CommRing R] (y : Vec 5 R) (e : Vec 6 R) :
    ∑ t, y t ^ 2 = ∑ h : Fin 10, squares y e h.castSucc := by
  rw [← sum_fiberwise (s := univ) (fun t : Fin (5 * 256) => (⟨t.val / 128, by omega⟩ : Fin 10))]
  refine sum_congr rfl fun h _ => ?_
  simp only [squares, Fin.val_castSucc, h.isLt, if_true, Fin.ext_iff]

theorem at_low (L : Limits) (h : Fin 10) : L.at h.castSucc = L.y := if_pos h.isLt
theorem at_last (L : Limits) : L.at (Fin.last 10) = L.e := rfl

variable (b : ∀ h, squares y e h ≤ (L.at h : ℤ) ^ 2)
include b

theorem sum_y : ∑ t, y t ^ 2 ≤ 10 * (L.y : ℤ) ^ 2 := by
  rw [sum_halves y e]
  refine (sum_le_card_nsmul _ _ ((L.y : ℤ) ^ 2) fun h _ => by simpa only [at_low] using b h.castSucc).trans_eq (by simp)
theorem sum_e : ∑ t, e t ^ 2 ≤ (L.e : ℤ) ^ 2 := b (Fin.last 10)
theorem abs_y (t) : |y t| ≤ L.y := by
  refine abs_le_of_sq_le_sq' (le_trans ?_ ((b (Fin.castSucc ⟨t.val / 128, by omega⟩)).trans_eq (by rw [at_low]))) (by positivity) |> abs_le.2
  rw [squares, if_pos (by simp; omega)]
  exact single_le_sum (f := fun t => y t ^ 2) (fun _ _ => sq_nonneg _) (by simp)
theorem abs_e (t) : |e t| ≤ L.e :=
  abs_le.2 (abs_le_of_sq_le_sq' ((single_le_sum (f := fun t => e t ^ 2) (fun _ _ => sq_nonneg _) (mem_univ t)).trans (sum_e b))
    (by positivity))

/-- The four roots of a bound: their squares fill the equation, and the last three are short. -/
theorem roots (h : Fin 11) (small : L.at h ≤ 2 ^ 20) :
    let n := 4 * ((L.at h : ℤ) ^ 2 - squares y e h) + 1
    ∑ j, Squares.four n j ^ 2 = n ∧ Squares.four n 0 ^ 2 ≤ 4 * (L.at h : ℤ) ^ 2 + 1 ∧
      ∑ j : Fin 3, Squares.four n j.succ ^ 2 ≤ 8 * (L.at h : ℤ) + 8 := by
  intro n
  have s0 := squares_nonneg y e h
  have top : n ≤ 4 * (L.at h : ℤ) ^ 2 + 1 := by simp only [n]; linarith
  have small' : (L.at h : ℤ) ≤ 2 ^ 20 := by exact_mod_cast small
  obtain ⟨⟨sum, -⟩, short⟩ := Squares.fourSquares n (by simp only [n]; linarith [b h]) (by nlinarith [(L.at h).cast_nonneg (α := ℤ)])
    (by simp only [n]; omega)
  refine ⟨sum, ?_, ?_⟩
  · rw [Fin.sum_univ_succ] at sum
    linarith [sum_nonneg (s := univ) fun (j : Fin 3) _ => sq_nonneg (Squares.four n j.succ)]
  · have : √(n : ℝ) ≤ 2 * L.at h + 1 := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have : (n : ℝ) ≤ 4 * (L.at h : ℝ) ^ 2 + 1 := by exact_mod_cast top
      nlinarith [(L.at h).cast_nonneg (α := ℝ)]
    have : ((∑ j : Fin 3, Squares.four n j.succ ^ 2 : ℤ) : ℝ) ≤ ((8 * (L.at h : ℤ) + 8 : ℤ) : ℝ) := by push_cast at short ⊢; linarith
    exact_mod_cast this

/-- A bound on the sum of `(D² + 1)/4^m` over all entries. -/
def total (L : Limits) : ℝ := (10 * (L.y : ℝ) ^ 2 + 1280) / 4 ^ (L.size + 3) + ((L.e : ℝ) ^ 2 + 1536) / 4 ^ 16 +
  (10 * ((4 * (L.y : ℝ) ^ 2 + 2) / 4 ^ 24 + (8 * L.y + 11) / 4 ^ 14) + ((4 * (L.e : ℝ) ^ 2 + 2) / 4 ^ 24 + (8 * L.e + 11) / 4 ^ 14))

theorem sum_le_total (hy : L.y ≤ 2 ^ 20) (he : L.e ≤ 2 ^ 20) (two : Bool) :
    ∑ t, (((L.entry y e two t).D : ℝ) ^ 2 + 1) / 4 ^ (L.entry y e two t).m ≤ total L := by
  have small (h) : L.at h ≤ 2 ^ 20 := by unfold Limits.at; split_ifs <;> assumption
  have row (h : Fin 11) : ∑ j : Fin 4, (((L.entry y e two (.inr (.inr (h, j)))).D : ℝ) ^ 2 + 1) / 4 ^ (L.entry y e two (.inr (.inr (h, j)))).m ≤
      (4 * (L.at h : ℝ) ^ 2 + 2) / 4 ^ 24 + (8 * L.at h + 11) / 4 ^ 14 := by
    obtain ⟨-, r0, r1⟩ := roots b h (small h)
    rw [Fin.sum_univ_succ]
    simp only [Limits.entry, if_true, Fin.succ_ne_zero, if_false, ← sum_div, sum_add_distrib]
    have r0' := (Int.cast_le (R := ℝ)).2 r0
    have r1' := (Int.cast_le (R := ℝ)).2 r1
    push_cast at r0' r1'
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    gcongr ?_ / _ + ?_ / _ <;> linarith
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, ← add_assoc, total]
  have ry := (Int.cast_le (R := ℝ)).2 (sum_y b)
  have re := (Int.cast_le (R := ℝ)).2 (sum_e b)
  push_cast at ry re
  refine add_le_add (add_le_add ?_ ?_) ?_
  · simp only [Limits.entry, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
    gcongr; norm_num
  · simp only [Limits.entry, ← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin]
    gcongr; norm_num
  · rw [Fin.sum_univ_castSucc]
    refine add_le_add ?_ (row _)
    refine (sum_le_card_nsmul _ _ _ fun h _ => (row h.castSucc).trans_eq (by rw [at_low])).trans_eq (by simp [mul_add])

theorem in_range (hy : L.y ≤ 2 ^ 20) (he : L.e ≤ 2 ^ 20) (hm : 13 ≤ L.size) (two : Bool) (t) :
    |(L.entry y e two t).D| ≤ 2 ^ ((L.entry y e two t).m + 4) := by
  have small (h) : L.at h ≤ 2 ^ 20 := by unfold Limits.at; split_ifs <;> assumption
  rcases t with t | t | ⟨h, j⟩
  · exact (abs_y b t).trans ((by exact_mod_cast hy : (L.y : ℤ) ≤ 2 ^ 20).trans (pow_le_pow_right₀ one_le_two (by simp [Limits.entry]; omega)))
  · exact (abs_e b t).trans (by exact_mod_cast he)
  · obtain ⟨-, r0, r1⟩ := roots b h (small h)
    have small' : (L.at h : ℤ) ≤ 2 ^ 20 := by exact_mod_cast small h
    have pos := (L.at h).cast_nonneg (α := ℤ)
    refine abs_le.2 (abs_le_of_sq_le_sq' ?_ (by positivity))
    refine Fin.cases ?_ (fun j => ?_) j
    · exact r0.trans (by simp only [Limits.entry, if_true]; norm_num at small' ⊢; nlinarith)
    · refine ((single_le_sum (f := fun j : Fin 3 => Squares.four _ j.succ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)).trans r1).trans ?_
      simp only [Limits.entry, Fin.succ_ne_zero, if_false]; norm_num at small' ⊢; linarith

omit b in
theorem square_le (x : Masks.Entry) : x.square ≤ (if x.two then 1 / 2 else 1) * (((x.D : ℝ) ^ 2 + 1) / 4 ^ x.m) / 4 ^ 43 := by
  rw [Masks.Entry.square, pow_add, ← div_div]
  split_ifs
  · exact le_of_eq (by ring)
  · rw [one_mul]; gcongr; linarith

omit b in
theorem total_le {x : Coin.Row × Limits} (h : x ∈ limits) : x.2.y ≤ 2 ^ 20 ∧ x.2.e ≤ 2 ^ 20 ∧ 13 ≤ x.2.size ∧ total x.2 ≤ x.2.sum := by
  rcases mem_limits h with e | e | e <;> rw [e] <;> norm_num [total]
end Responses
open Responses

theorem priced : Priced := by
  intro x hx y e b
  obtain ⟨hy, he, hm, ht⟩ := total_le hx
  refine ⟨fun h => ?_, fun two => ⟨in_range b hy he hm two, ?_⟩⟩
  · have := (Responses.roots b h (by unfold Limits.at; split_ifs <;> assumption)).1
    simp only [Limits.entry]
    linarith
  · have same (t) : (x.2.entry y e two t).two = two := by rcases t with t | t | t <;> rfl
    refine (sum_le_sum fun t _ => square_le _).trans ?_
    simp only [same, ← sum_div, ← mul_sum]
    have := (sum_le_total b hy he two).trans ht
    gcongr
    split_ifs <;> linarith

end Pingo.Robust.Proof
