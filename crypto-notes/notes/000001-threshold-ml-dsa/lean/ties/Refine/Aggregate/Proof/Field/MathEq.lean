import Aggregate.Outer.Statement.Constraints

open Finset

namespace Refine.Aggregate.Math.Field

open Aggregate.Iop

variable {E : Type} [Field E]

def pt (l : List E) : ℕ → E := fun k => l.getD k 0

theorem pt_lt {l : List E} {k : ℕ} (h : k < l.length) : pt l k = l[k] := by
  simp [pt, h]

theorem pt_cons_zero (x : E) (l : List E) : pt (x :: l) 0 = x := rfl

def dotN (n : ℕ) (a b : ℕ → E) : E := ∑ i ∈ range n, a i * b i

theorem dotN_succ (n : ℕ) (a b : ℕ → E) : dotN (n + 1) a b = dotN n a b + a n * b n :=
  sum_range_succ _ _

def dotL (a b : List E) : E := (List.zipWith (· * ·) a b).sum

theorem dotL_eq : ∀ a b : List E, dotL a b = dotN (min a.length b.length) (pt a) (pt b)
  | [], _ => by simp [dotL, dotN]
  | _ :: _, [] => by simp [dotL, dotN]
  | x :: a, y :: b => by
    have ih := dotL_eq a b
    simp only [dotL, dotN] at ih ⊢
    rw [List.length_cons, List.length_cons, Nat.succ_min_succ, sum_range_succ', List.zipWith_cons_cons,
      List.sum_cons, ih, add_comm]
    rfl

theorem eqPt_succ (n : ℕ) (a b : ℕ → E) : eqPt (n + 1) a b = eqPt n a b * (1 + a n + b n) :=
  prod_range_succ _ _

theorem shift_and_one (i k : ℕ) : (i >>> k) &&& 1 = 1 ↔ i.testBit k = true := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp

theorem eqv_zero (p : ℕ → E) (j : ℕ) : eqv 0 p j = 1 := rfl

theorem eqv_succ (n : ℕ) (p : ℕ → E) (j : ℕ) :
    eqv (n + 1) p j = eqv n p j * if j.testBit n then p n else 1 + p n := prod_range_succ _ _

theorem eqv_succ_shift (n : ℕ) (p : ℕ → E) (j : ℕ) :
    eqv (n + 1) p j = eqv n p j * if (j >>> n) &&& 1 = 1 then p n else 1 + p n := by
  rw [eqv_succ]; simp only [shift_and_one]

theorem eqv_congr {n : ℕ} {p q : ℕ → E} (h : ∀ b < n, p b = q b) (j : ℕ) : eqv n p j = eqv n q j :=
  prod_congr rfl fun b hb => by rw [h b (mem_range.1 hb)]

theorem eqv_low {k j : ℕ} (p : ℕ → E) (h : j < 2 ^ k) : eqv (k + 1) p j = eqv k p j * (1 + p k) := by
  rw [eqv_succ, Nat.testBit_lt_two_pow h]; simp

theorem eqv_high {k j : ℕ} (p : ℕ → E) (h : j < 2 ^ k) :
    eqv (k + 1) p (2 ^ k + j) = eqv k p j * p k := by
  rw [eqv_succ, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h]
  simp only [Bool.not_false, if_true]
  congr 1
  exact prod_congr rfl fun b hb => by rw [Nat.testBit_two_pow_add_gt (mem_range.1 hb)]

theorem eqv_eq_sub [CharP E 2] (n : ℕ) (p : ℕ → E) (j : ℕ) :
    eqv n p j = ∏ i ∈ range n, if j.testBit i then p i else 1 - p i := by
  simp only [eqv, CharTwo.sub_eq_add]

def eqTab (s : E) (n : ℕ) (p : ℕ → E) : List E := (List.range (2 ^ n)).map fun j => s * eqv n p j

theorem length_eqTab (s : E) (n : ℕ) (p : ℕ → E) : (eqTab s n p).length = 2 ^ n := by simp [eqTab]

theorem pt_eqTab (s : E) {n j : ℕ} (p : ℕ → E) (h : j < 2 ^ n) :
    pt (eqTab s n p) j = s * eqv n p j := by
  simp [pt, eqTab, h]

def tabAt (s : E) (p : ℕ → E) (k i j : ℕ) : E :=
  if i ≤ j ∧ j < 2 ^ k then s * eqv k p j else if j < 2 ^ k + i then s * eqv (k + 1) p j else 0

def tabState (m : ℕ) (s : E) (p : ℕ → E) (k i : ℕ) : List E := (List.range m).map (tabAt s p k i)

theorem length_tabState (m : ℕ) (s : E) (p : ℕ → E) (k i : ℕ) : (tabState m s p k i).length = m := by
  simp [tabState]

theorem getElem_tabState {m : ℕ} (s : E) (p : ℕ → E) (k i j : ℕ)
    (h : j < (tabState m s p k i).length) : (tabState m s p k i)[j] = tabAt s p k i j := by
  simp [tabState]

theorem tabAt_self (s : E) (p : ℕ → E) {k i : ℕ} (h : i < 2 ^ k) :
    tabAt s p k i i = s * eqv k p i := by simp [tabAt, h]

theorem tabAt_step (s : E) (p : ℕ → E) {k i : ℕ} (h : i < 2 ^ k) (j : ℕ) :
    tabAt s p k (i + 1) j =
      if j = i then tabAt s p k i i + tabAt s p k i i * p k
      else if j = 2 ^ k + i then tabAt s p k i i * p k else tabAt s p k i j := by
  rw [tabAt_self s p h]
  by_cases h1 : j = i
  · subst h1
    rw [if_pos rfl, tabAt, if_neg (by omega), if_pos (by omega), eqv_low p h]; ring
  rw [if_neg h1]
  by_cases h2 : j = 2 ^ k + i
  · subst h2
    rw [if_pos rfl, tabAt, if_neg (by omega), if_pos (by omega), eqv_high p h]; ring
  rw [if_neg h2, tabAt, tabAt]
  have e1 : (i + 1 ≤ j ∧ j < 2 ^ k) ↔ (i ≤ j ∧ j < 2 ^ k) := by omega
  have e2 : j < 2 ^ k + (i + 1) ↔ j < 2 ^ k + i := by omega
  simp only [e1, e2]

theorem tabAt_end (s : E) (p : ℕ → E) (k j : ℕ) : tabAt s p k (2 ^ k) j = tabAt s p (k + 1) 0 j := by
  rw [tabAt, tabAt, if_neg (by omega), pow_succ]
  by_cases h : j < 2 ^ k + 2 ^ k
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), if_neg (by omega)]

theorem tabState_end (m : ℕ) (s : E) (p : ℕ → E) (k : ℕ) :
    tabState m s p k (2 ^ k) = tabState m s p (k + 1) 0 :=
  List.map_congr_left fun j _ => tabAt_end s p k j

theorem tabState_done (s : E) (p : ℕ → E) (n : ℕ) : tabState (2 ^ n) s p n 0 = eqTab s n p :=
  List.map_congr_left fun j hj => by rw [tabAt, if_pos ⟨by omega, List.mem_range.1 hj⟩]

theorem push_start (p : ℕ → E) : tabState (2 ^ 0 + 0) 1 p 0 0 = [1] := by
  simp [tabState, tabAt, eqv_zero]

theorem push_step (s : E) (p : ℕ → E) {k i : ℕ} (h : i < 2 ^ k) :
    (tabState (2 ^ k + i) s p k i).set i (tabAt s p k i i + tabAt s p k i i * p k) ++
      [tabAt s p k i i * p k] = tabState (2 ^ k + (i + 1)) s p k (i + 1) := by
  apply List.ext_getElem
  · simp [length_tabState]; omega
  intro j h1 h2
  rw [getElem_tabState, tabAt_step s p h, List.getElem_append]
  simp only [List.length_set, length_tabState, List.getElem_set, getElem_tabState,
    List.getElem_singleton]
  rw [length_tabState] at h2
  by_cases hj : j < 2 ^ k + i
  · rw [dif_pos hj]
    by_cases h3 : j = i
    · simp [h3]
    · rw [if_neg (Ne.symm h3), if_neg h3, if_neg (by omega)]
  · rw [dif_neg hj, if_neg (by omega), if_pos (by omega)]

theorem push_end (s : E) (p : ℕ → E) (k : ℕ) :
    tabState (2 ^ k + 2 ^ k) s p k (2 ^ k) = tabState (2 ^ (k + 1) + 0) s p (k + 1) 0 := by
  rw [tabState_end, pow_succ, Nat.mul_two]; rfl

theorem fill_start (m : ℕ) (s : E) (p : ℕ → E) :
    (List.replicate m (0 : E)).set 0 s = tabState m s p 0 0 := by
  apply List.ext_getElem
  · simp [length_tabState]
  intro j h1 h2
  rw [getElem_tabState, List.getElem_set, tabAt]
  by_cases h : j = 0
  · simp [h, eqv_zero]
  · rw [if_neg (Ne.symm h), if_neg (by omega), if_neg (by omega)]; simp

theorem fill_step (m : ℕ) (s : E) (p : ℕ → E) {k i : ℕ} (h : i < 2 ^ k) :
    ((tabState m s p k i).set i (tabAt s p k i i + tabAt s p k i i * p k)).set (2 ^ k + i)
      (tabAt s p k i i * p k) = tabState m s p k (i + 1) := by
  rw [List.set_comm _ _ (by omega)]
  apply List.ext_getElem
  · simp [length_tabState]
  intro j h1 h2
  rw [getElem_tabState, tabAt_step s p h, List.getElem_set, List.getElem_set, getElem_tabState]
  simp only [eq_comm (a := j)]

theorem pt_tabState {m : ℕ} (s : E) (p : ℕ → E) (k i : ℕ) {j : ℕ} (h : j < m) :
    pt (tabState m s p k i) j = tabAt s p k i j := by
  rw [pt_lt (by rwa [length_tabState]), getElem_tabState]

end Refine.Aggregate.Math.Field
