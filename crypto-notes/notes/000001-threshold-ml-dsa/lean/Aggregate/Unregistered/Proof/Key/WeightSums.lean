import Aggregate.Circuit.Proof.MessageRows.Table
import Aggregate.Unregistered.Statement.Key.WideDefs
open Aggregate.Circuit.Rounds.Circ.Slot Aggregate.Circuit.Rounds.Circ.Slot.Each

open Finset

namespace Aggregate.Circuit.Unregistered.Weight

open Aggregate.Circuit.Rounds.Circ.Slot.Each (eqN ext eqN_add)

variable {E : Type} [CommRing E]

def pr (n : ℕ) (o z : ℕ → E) (j : ℕ) : E := ∏ i ∈ range n, if j.testBit i then o i else z i

def ee (a b : E) : E := 1 + a + b
def zz (a b : E) : E := 1 + a + b + a * b

theorem s_rho (o z : ℕ → E) : ∑ t ∈ range 8, pr 7 o z (120 + t) =
    (o 0 + z 0) * (o 1 + z 1) * (o 2 + z 2) * o 3 * (o 4 * o 5 * o 6) := by
  simp +decide only [pr, sum_range_succ, prod_range_succ, sum_range_zero, prod_range_zero, if_true, if_false]
  ring

theorem s_mu (o z : ℕ → E) : ∑ t ∈ range 8, pr 7 o z (112 + t) =
    (o 0 + z 0) * (o 1 + z 1) * (o 2 + z 2) * z 3 * (o 4 * o 5 * o 6) := by
  simp +decide only [pr, sum_range_succ, prod_range_succ, sum_range_zero, prod_range_zero, if_true, if_false]
  ring

theorem s_blocks (o z : ℕ → E) : ∑ b ∈ range 30, pr 5 o z b =
    (o 0 + z 0) * ((o 1 + z 1) * (o 2 + z 2) * (o 3 + z 3) * (o 4 + z 4) - o 1 * o 2 * (o 3 * o 4)) := by
  simp +decide only [pr, sum_range_succ, prod_range_succ, sum_range_zero, prod_range_zero, if_true, if_false]
  ring

theorem s_six (o z : ℕ → E) : ∑ k ∈ range 6, pr 3 o z k = (o 0 + z 0) * ((o 1 + z 1) * (o 2 + z 2) - o 1 * o 2) := by
  simp +decide only [pr, sum_range_succ, prod_range_succ, sum_range_zero, prod_range_zero, if_true, if_false]
  ring

theorem s_four (o z : ℕ → E) : ∑ y ∈ range 4, pr 2 o z y = (o 0 + z 0) * (o 1 + z 1) := by
  simp +decide only [pr, sum_range_succ, prod_range_succ, sum_range_zero, prod_range_zero, if_true, if_false]
  ring

theorem s_planes (o z : ℕ → E) : ∑ e ∈ range 23, pr 5 o z e =
    (o 0 + z 0) * (o 1 + z 1) * (o 2 + z 2) * ((o 3 + z 3) * (o 4 + z 4) - o 3 * o 4) - o 0 * o 1 * o 2 * z 3 * o 4 := by
  simp +decide only [pr, sum_range_succ, prod_range_succ, sum_range_zero, prod_range_zero, if_true, if_false]
  ring

theorem s_own (o z : ℕ → E) :
    ((List.range' 92 4 ++ List.range' 119 9).map (pr 7 o z)).sum + ∑ e ∈ range 23, pr 7 o z (96 + e) =
    ((o 0 + z 0) * (o 1 + z 1) * (o 2 + z 2) * (o 3 + z 3) * (o 4 + z 4) * o 5 +
      (o 0 + z 0) * (o 1 + z 1) * o 2 * o 3 * o 4 * z 5) * o 6 := by
  rw [show List.range' 92 4 ++ List.range' 119 9 = [92, 93, 94, 95, 119, 120, 121, 122, 123, 124, 125, 126, 127] from rfl]
  simp +decide only [pr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sum_range_succ, prod_range_succ,
    sum_range_zero, prod_range_zero, if_true, if_false]
  ring

theorem s_grid (f g : ℕ → E) : ∑ x ∈ range 24, f (x % 6) * g (x / 6) = (∑ k ∈ range 6, f k) * ∑ y ∈ range 4, g y := by
  simp only [sum_range_succ, sum_range_zero, Nat.reduceMod, Nat.reduceDiv]
  ring

theorem eq_lane31 (x : ℕ → E) (k y t : ℕ) (hk : k < 8) (hy : y < 4) (ht : t < 128) :
    eqN 13 x (lane31 k y t) = eqN 7 x t * eqN 3 (fun i => x (7 + i)) k * eqN 2 (fun i => x (10 + i)) y * x 12 := by
  have h1 := eqN_add 7 6 x t (k + 2 ^ 3 * (y + 2 ^ 2 * 1)) (by omega)
  have h2 := eqN_add 3 3 (fun i => x (7 + i)) k (y + 2 ^ 2 * 1) (by omega)
  have h3 := eqN_add 2 1 (fun i => x (7 + (3 + i))) y 1 (by omega)
  have h4 : eqN 1 (fun i => x (7 + (3 + (2 + i)))) 1 = x 12 := by simp +decide [eqN]
  rw [show lane31 k y t = t + 2 ^ 7 * (k + 2 ^ 3 * (y + 2 ^ 2 * 1)) by unfold lane31; ring]
  refine h1.trans ?_
  rw [show (6 : ℕ) = 3 + 3 from rfl, h2, show eqN 3 (fun i => x (7 + (3 + i))) (y + 2 ^ 2 * 1) = _ from h3, h4]
  simp only [← Nat.add_assoc, Nat.reduceAdd]
  ring

theorem eq_lane30 (x : ℕ → E) (b t : ℕ) (hb : b < 32) (ht : t < 128) :
    eqN 13 x (128 * b + t) = eqN 7 x t * eqN 5 (fun i => x (7 + i)) b * (1 - x 12) := by
  have h1 := eqN_add 7 6 x t b (by omega)
  have h2 := eqN_add 5 1 (fun i => x (7 + i)) b 0 (by omega)
  have h4 : eqN 1 (fun i => x (7 + (5 + i))) 0 = 1 - x 12 := by simp +decide [eqN]
  rw [show 128 * b + t = t + 2 ^ 7 * b by ring]
  refine h1.trans ?_
  rw [Nat.mul_zero, Nat.add_zero, h4] at h2
  rw [show eqN 6 (fun i => x (7 + i)) b = _ from h2]
  ring

theorem eq_copy (x : ℕ → E) (e : ℕ) (he : e < 32) : eqN 7 x (96 + e) = eqN 5 x e * (x 5 * x 6) := by
  have h1 := eqN_add 5 2 x e 3 (by omega)
  have h2 : eqN 2 (fun i => x (5 + i)) 3 = x 5 * x 6 := by simp +decide [eqN, prod_range_succ]
  rw [show 96 + e = e + 2 ^ 5 * 3 by ring, ← h2]
  exact h1

theorem eq_source (x : ℕ → E) (y e : ℕ) (hy : y < 4) :
    eqN 7 x (y + 4 * e) = eqN 2 x y * eqN 5 (fun i => x (2 + i)) e := eqN_add 2 5 x y e (by omega)

def kb (x : ℕ → E) (i : ℕ) : E := if i = 0 then x 7 else x (9 + i)

theorem eq_block (x : ℕ → E) (k : ℕ) (hk : k < 6) :
    eqN 3 (fun i => x (7 + i)) (6 + k % 2) * eqN 2 (fun i => x (10 + i)) (k / 2) = x 8 * x 9 * eqN 3 (kb x) k := by
  interval_cases k <;> simp +decide [eqN, kb, prod_range_succ] <;> ring

theorem ext_pow (X : E) (x : ℕ → E) : ∀ n, Each.ext n (fun b => X ^ b) x = ∏ k ∈ range n, (1 - x k + x k * X ^ 2 ^ k)
  | 0 => by simp [Each.ext, eqN]
  | n + 1 => by
    have ih := ext_pow X x n
    unfold Each.ext at ih ⊢
    rw [prod_range_succ, ← ih, pow_succ, mul_two, sum_range_add, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have h0 := eqN_add n 1 x j 0 hj'
    have h1 := eqN_add n 1 x j 1 hj'
    rw [show j + 2 ^ n * 0 = j by simp] at h0
    rw [Nat.mul_one, Nat.add_comm j] at h1
    dsimp only
    rw [h0, h1, pow_add]
    simp +decide [eqN]
    ring

section
variable [CharP E 2]

theorem two0 : (2 : E) = 0 := CharTwo.two_eq_zero

theorem zz_eq (a b : E) : (1 - a) * (1 - b) = zz a b := by
  unfold zz; linear_combination (-a - b) * (two0 (E := E))

theorem oz (a b : E) : a * b + zz a b = ee a b := by
  unfold zz ee; linear_combination (a * b) * (two0 (E := E))

theorem eq_mul (n : ℕ) (x y : ℕ → E) (j : ℕ) :
    eqN n x j * eqN n y j = pr n (fun i => x i * y i) (fun i => zz (x i) (y i)) j := by
  unfold eqN pr
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by split_ifs; exacts [rfl, zz_eq _ _]

theorem ext_pow_two (X : E) (x : ℕ → E) :
    Each.ext 6 (fun b => X ^ b) x = ∏ k ∈ range 6, (1 + x k * (1 + X ^ 2 ^ k)) := by
  rw [ext_pow]
  exact prod_congr rfl fun k _ => by linear_combination (-x k) * (two0 (E := E))

end

end Aggregate.Circuit.Unregistered.Weight
