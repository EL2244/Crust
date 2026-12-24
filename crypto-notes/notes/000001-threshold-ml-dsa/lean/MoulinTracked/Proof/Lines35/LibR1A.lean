import Mathlib

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.R1

def zs (b : Bool) : ℤ := if b then 1 else -1

def S1 {n : ℕ} (c : Fin n → ℤ) (j : ℕ) : ℤ := ∑ ε : Fin n → Bool, (∑ x, c x * zs (ε x)) ^ j

def ev (p : ℕ) : ℤ := if Even p then 2 else 0

lemma coin_sum (c A : ℤ) (j : ℕ) :
    ∑ b : Bool, (c * zs b + A) ^ j =
      ∑ p ∈ range (j + 1), ev p * (j.choose p : ℤ) * c ^ p * A ^ (j - p) := by
  rw [Fintype.sum_bool]
  simp only [zs, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg]
  rw [add_pow, add_pow, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rcases Nat.even_or_odd p with he | ho
  · rw [ev, if_pos he, he.neg_pow]; ring
  · rw [ev, if_neg (Nat.not_even_iff_odd.2 ho), ho.neg_pow]; ring

lemma S1_succ {n : ℕ} (c : Fin (n + 1) → ℤ) (j : ℕ) :
    S1 c j = ∑ p ∈ range (j + 1), ev p * (j.choose p : ℤ) * c 0 ^ p * S1 (Fin.tail c) (j - p) := by
  unfold S1
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  have e : ∀ (b : Bool) (e : Fin n → Bool),
      ∑ x, c x * zs ((Fin.consEquiv fun _ => Bool) (b, e) x) =
        c 0 * zs b + ∑ x, Fin.tail c x * zs (e x) := fun b e => by
    rw [Fin.sum_univ_succ]
    rfl
  simp only [e]
  rw [sum_comm]
  simp only [coin_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]

def momVec (N : ℕ) : List ℤ → List ℤ
  | [] => (List.range (N + 1)).map fun j => if j = 0 then 1 else 0
  | c :: L =>
    let m := momVec N L
    (List.range (N + 1)).map fun j =>
      ∑ p ∈ range (j + 1), ev p * (j.choose p : ℤ) * c ^ p * m.getD (j - p) 0

lemma getD_map_range (N j : ℕ) (hj : j ≤ N) (f : ℕ → ℤ) :
    ((List.range (N + 1)).map f).getD j 0 = f j := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
  rfl

theorem S1_momVec (N : ℕ) : ∀ (L : List ℤ) (j : ℕ), j ≤ N →
    S1 (fun x : Fin L.length => L.get x) j = (momVec N L).getD j 0
  | [], j, hj => by
    rw [momVec, getD_map_range N j hj]
    show (∑ ε : Fin 0 → Bool, (∑ x : Fin 0, _ * zs (ε x)) ^ j) = _
    rw [Fintype.sum_unique]
    rcases j with _ | j
    · simp
    · simp
  | c :: L, j, hj => by
    rw [S1_succ, momVec, getD_map_range N j hj]
    refine sum_congr rfl fun p hp => ?_
    have hp' : j - p ≤ N := by omega
    rw [← S1_momVec N L (j - p) hp']
    rfl

end MoulinTracked.Proof.Signs35.R1
