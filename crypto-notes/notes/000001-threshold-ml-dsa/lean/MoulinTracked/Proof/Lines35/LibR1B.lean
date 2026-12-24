import MoulinTracked.Proof.Lines35.LibLinesA
import MoulinTracked.Proof.Lines35.LibR1A

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs35.R1

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

lemma zs_cast (b : Bool) : ((zs b : ℤ) : ℝ) = if b then 1 else -1 := by cases b <;> simp [zs]

lemma sum_cons {n : ℕ} (v : Fin (n + 1) → ℤ) (b : Bool) (e : Fin n → Bool) :
    ∑ x, v x * zs ((Fin.consEquiv fun _ => Bool) (b, e) x) = v 0 * zs b + ∑ x, Fin.tail v x * zs (e x) := by
  rw [Fin.sum_univ_succ]; rfl

theorem indep : ∀ {n : ℕ} (c d : Fin n → ℤ), (∀ x, c x = 0 ∨ d x = 0) → ∀ (f g : ℤ → ℝ),
    (2 : ℝ) ^ n * ∑ ε : Fin n → Bool, f (∑ x, c x * zs (ε x)) * g (∑ x, d x * zs (ε x)) =
      (∑ ε : Fin n → Bool, f (∑ x, c x * zs (ε x))) * ∑ ε : Fin n → Bool, g (∑ x, d x * zs (ε x))
  | 0, c, d, _, f, g => by simp [Fintype.sum_unique]
  | n + 1, c, d, hcd, f, g => by
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, ← (Fin.consEquiv fun _ => Bool).sum_comp,
      ← (Fin.consEquiv fun _ => Bool).sum_comp]
    simp only [Fintype.sum_prod_type, sum_cons]
    have ih := indep (Fin.tail c) (Fin.tail d) (fun x => hcd x.succ)
    rcases hcd 0 with h0 | h0
    · simp only [h0, zero_mul, zero_add]
      have h1 := ih f (fun z => g (d 0 * zs true + z))
      have h2 := ih f (fun z => g (d 0 * zs false + z))
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, pow_succ]
      linear_combination 2 * h1 + 2 * h2
    · simp only [h0, zero_mul, zero_add]
      have h1 := ih (fun z => f (c 0 * zs true + z)) g
      have h2 := ih (fun z => f (c 0 * zs false + z)) g
      rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool, pow_succ]
      linear_combination 2 * h1 + 2 * h2

def lowc : Fin 93 → ℤ := fun x => if x.val < 4 then 1 else 0
def highc (w : Fin 93 → ℤ) : Fin 93 → ℤ := fun x => if x.val < 4 then 0 else w x

lemma S1_cons {n : ℕ} (c0 : ℤ) (v : Fin n → ℤ) (j : ℕ) :
    S1 (Fin.cons c0 v : Fin (n + 1) → ℤ) j = ∑ b : Bool, ∑ ε : Fin n → Bool, (c0 * zs b + ∑ x, v x * zs (ε x)) ^ j := by
  unfold S1
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type]
  simp only [sum_cons, Fin.cons_zero, Fin.tail_cons]

theorem tl_pow_sum {ι Pt : Type} [Fintype ι] [DecidableEq ι] (G : PLines ι Pt 93) (a : ι) (hlow : G.low = 4)
    (hh : G.h ≠ 0) (j : ℕ) :
    ∑ ω : LCoin 93, G.tl a ω ^ j =
      (S1 (Fin.cons 40 lowc : Fin 94 → ℤ) j : ℝ) * (S1 (Fin.cons 21 (highc (G.w a)) : Fin 94 → ℤ) j : ℝ) /
        (2 ^ 93 * G.h ^ j) := by
  set L : (Fin 93 → Bool) → ℤ := fun ε => ∑ x, lowc x * zs (ε x) with hL
  set Hh : (Fin 93 → Bool) → ℤ := fun ε => ∑ x, highc (G.w a) x * zs (ε x) with hH
  have hA : ∀ ε : Fin 93 → Bool, ((L ε : ℤ) : ℝ) =
      ∑ x : Fin 93, (if x.val < G.low then (if ε x then (1 : ℝ) else -1) else 0) := fun ε => by
    simp only [hL, Int.cast_sum, Int.cast_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [lowc, hlow, zs_cast]
    split_ifs <;> simp
  have hB : ∀ ε : Fin 93 → Bool, ((Hh ε : ℤ) : ℝ) =
      ∑ x : Fin 93, (if x.val < G.low then 0 else (G.w a x : ℝ) * (if ε x then (1 : ℝ) else -1)) :=
    fun ε => by
    simp only [hH, Int.cast_sum, Int.cast_mul]
    refine sum_congr rfl fun x _ => ?_
    simp only [highc, hlow, zs_cast]
    split_ifs <;> simp
  have et : ∀ ω : LCoin 93, G.tl a ω =
      (((40 * zs ω.2.1 + L ω.1 : ℤ) : ℝ) / G.h) * ((21 * zs ω.2.2 + Hh ω.1 : ℤ) : ℝ) := fun ω => by
    rw [Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, zs_cast, zs_cast, hA, hB]
    rfl
  let f : ℤ → ℝ := fun z => ∑ b : Bool, (((40 * zs b + z : ℤ) : ℝ) / G.h) ^ j
  let g : ℤ → ℝ := fun z => ∑ b : Bool, (((21 * zs b + z : ℤ) : ℝ)) ^ j
  have e1 : ∑ ω : LCoin 93, G.tl a ω ^ j = ∑ ε : Fin 93 → Bool, f (L ε) * g (Hh ε) := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun ε _ => ?_
    rw [Fintype.sum_prod_type]
    show _ = (∑ b : Bool, (((40 * zs b + L ε : ℤ) : ℝ) / G.h) ^ j) * ∑ b : Bool, (((21 * zs b + Hh ε : ℤ) : ℝ)) ^ j
    rw [Finset.sum_mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
    rw [et, mul_pow]
  have hind := indep lowc (highc (G.w a)) (fun x => by unfold lowc highc; split_ifs <;> simp) f g
  have e2 : ∑ ε : Fin 93 → Bool, f (L ε) = (S1 (Fin.cons 40 lowc : Fin 94 → ℤ) j : ℝ) / G.h ^ j := by
    rw [S1_cons, sum_comm, Int.cast_sum, sum_div]
    refine sum_congr rfl fun ε _ => ?_
    rw [Int.cast_sum, sum_div]
    refine sum_congr rfl fun b _ => ?_
    rw [div_pow, Int.cast_pow]
  have e3 : ∑ ε : Fin 93 → Bool, g (Hh ε) = (S1 (Fin.cons 21 (highc (G.w a)) : Fin 94 → ℤ) j : ℝ) := by
    rw [S1_cons, sum_comm, Int.cast_sum]
    refine sum_congr rfl fun ε _ => ?_
    rw [Int.cast_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [Int.cast_pow]
  have hind' : (2 : ℝ) ^ 93 * ∑ ε : Fin 93 → Bool, f (L ε) * g (Hh ε) =
      (∑ ε : Fin 93 → Bool, f (L ε)) * ∑ ε : Fin 93 → Bool, g (Hh ε) := hind
  rw [e2, e3] at hind'
  rw [e1, eq_div_iff (mul_ne_zero (by positivity) (pow_ne_zero _ hh))]
  have hj : G.h ^ j ≠ 0 := pow_ne_zero _ hh
  field_simp at hind'
  linear_combination hind'

end MoulinTracked.Proof.Signs35.R1
