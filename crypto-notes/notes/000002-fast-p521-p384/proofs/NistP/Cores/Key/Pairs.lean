import NistP.Cores.Key.Apart
import NistP.Scalar.WindowGroup
/-! # The sums of a core that takes the rows as columns, `(S + A) + (S + B)`, are not exceptional on the comb entries of one point -/
namespace NistP.Cores.Pairs
open NistP.Sched

def pairLins (l : List (Lin × Lin)) : List Lin := l.flatMap fun q => [q.1, q.2, q.1 ++ q.2.map fun t => (-t.1, t.2), q.1 ++ q.2]

def sumLin (r : ℕ) : Lin := (List.range (4 * r)).map fun i => (keyWeight r 0 i, i)
def oneLin (i : ℕ) : Lin := [(1, i)]
def twoLin (i : ℕ) : Lin := [(1, i), (1, i + 1)]

def columnPairs (c : ℕ) : List (Lin × Lin) := (twoLin 0, twoLin 2) :: (List.range c).flatMap fun r =>
  [(oneLin (4 * r), oneLin (4 * r + 1)), (oneLin (4 * r + 2), oneLin (4 * r + 3))] ++ if r = 0 then [] else
    [(sumLin r, twoLin (4 * r)), (sumLin r, twoLin (4 * r + 2)), (sumLin r ++ twoLin (4 * r), sumLin r ++ twoLin (4 * r + 2))]

variable {A : Type} [AddCommGroup A]

theorem eval_append (env : List A) : ∀ l m : Lin, Lin.eval env (l ++ m) = Lin.eval env l + Lin.eval env m
  | [], _ => by simp [Lin.eval]
  | _ :: l, m => by simp only [List.cons_append, Lin.eval, eval_append env l m, add_assoc]

theorem eval_neg (env : List A) : ∀ l : Lin, Lin.eval env (l.map fun t => (-t.1, t.2)) = -Lin.eval env l
  | [] => by simp [Lin.eval]
  | _ :: l => by simp only [List.map_cons, Lin.eval, eval_neg env l, neg_smul, neg_add]

theorem addOk_of {env : List A} {ps} (h : ∀ l ∈ pairLins ps, Lin.eval env l ≠ 0) {a b : Lin} (m : (a, b) ∈ ps) :
    AddOk (Lin.eval env a) (Lin.eval env b) := by
  have k : ∀ l ∈ [a, b, a ++ b.map fun t => (-t.1, t.2), a ++ b], Lin.eval env l ≠ 0 := fun l hl => h l (List.mem_flatMap.2 ⟨_, m, hl⟩)
  simp only [List.forall_mem_cons, eval_append, eval_neg, ← sub_eq_add_neg] at k
  exact ⟨k.1, k.2.1, sub_ne_zero.1 k.2.2.1, fun e => k.2.2.2.1 (by rw [e, neg_add_cancel])⟩

variable {c : ℕ} {E : ℕ → A}

theorem getD_points {i : ℕ} (h : i < 4 * c) : ((List.range (4 * c)).map E).getD i 0 = E i := by
  simp [List.getD_eq_getElem?_getD, h]

theorem eval_oneLin {i : ℕ} (h : i < 4 * c) : Lin.eval ((List.range (4 * c)).map E) (oneLin i) = E i := by
  simp only [oneLin, Lin.eval, getD_points h, one_smul, add_zero]

theorem eval_twoLin {i : ℕ} (h : i + 1 < 4 * c) : Lin.eval ((List.range (4 * c)).map E) (twoLin i) = E i + E (i + 1) := by
  simp only [twoLin, Lin.eval, getD_points h, getD_points (show i < 4 * c by omega), one_smul, add_zero]

theorem eval_sumLin {r : ℕ} (h : r ≤ c) : Lin.eval ((List.range (4 * c)).map E) (sumLin r) = keySum r 0 E := by
  have : ∀ l : List ℕ, (∀ i ∈ l, i < 4 * c) → Lin.eval ((List.range (4 * c)).map E) (l.map fun i => (keyWeight r 0 i, i)) =
      (l.map fun i => keyWeight r 0 i • E i).sum := fun l => by
    induction l with
    | nil => intro; rfl
    | cons i l ih =>
      intro m
      simp only [List.map_cons, Lin.eval, List.sum_cons, getD_points (m i List.mem_cons_self), ih fun j hj => m j (List.mem_cons_of_mem _ hj)]
  exact this _ fun i hi => by have := List.mem_range.1 hi; omega

structure Columns (c : ℕ) (E : ℕ → A) : Prop where
  first : AddOk (E 0 + E 1) (E 2 + E 3)
  left : ∀ r < c, AddOk (E (4 * r)) (E (4 * r + 1))
  right : ∀ r < c, AddOk (E (4 * r + 2)) (E (4 * r + 3))
  next : ∀ r < c, r ≠ 0 → AddOk (keySum r 0 E) (E (4 * r) + E (4 * r + 1)) ∧ AddOk (keySum r 0 E) (E (4 * r + 2) + E (4 * r + 3)) ∧
    AddOk (keySum r 0 E + (E (4 * r) + E (4 * r + 1))) (keySum r 0 E + (E (4 * r + 2) + E (4 * r + 3)))

theorem columns_of {ps} (hc : 0 < c) (h : ∀ l ∈ pairLins ps, Lin.eval ((List.range (4 * c)).map E) l ≠ 0) (sub : columnPairs c ⊆ ps) : Columns c E := by
  have row : ∀ r < c, ∀ {a b}, (a, b) ∈ [(oneLin (4 * r), oneLin (4 * r + 1)), (oneLin (4 * r + 2), oneLin (4 * r + 3))] ++ (if r = 0 then [] else
      [(sumLin r, twoLin (4 * r)), (sumLin r, twoLin (4 * r + 2)), (sumLin r ++ twoLin (4 * r), sumLin r ++ twoLin (4 * r + 2))]) → AddOk _ _ :=
    fun r hr _ _ m => addOk_of h (sub (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨r, List.mem_range.2 hr, m⟩)))
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_, fun r hr z => ⟨?_, ?_, ?_⟩⟩
  · have := addOk_of h (sub List.mem_cons_self)
    rwa [eval_twoLin (by omega), eval_twoLin (by omega)] at this
  · have := row r hr (a := oneLin (4 * r)) (b := oneLin (4 * r + 1)) (by simp)
    rwa [eval_oneLin (by omega), eval_oneLin (by omega)] at this
  · have := row r hr (a := oneLin (4 * r + 2)) (b := oneLin (4 * r + 3)) (by simp)
    rwa [eval_oneLin (by omega), eval_oneLin (by omega)] at this
  · have := row r hr (a := sumLin r) (b := twoLin (4 * r)) (by simp [z])
    rwa [eval_sumLin hr.le, eval_twoLin (by omega)] at this
  · have := row r hr (a := sumLin r) (b := twoLin (4 * r + 2)) (by simp [z])
    rwa [eval_sumLin hr.le, eval_twoLin (by omega)] at this
  · have := row r hr (a := sumLin r ++ twoLin (4 * r)) (b := sumLin r ++ twoLin (4 * r + 2)) (by simp [z])
    rwa [eval_append, eval_append, eval_sumLin hr.le, eval_twoLin (by omega), eval_twoLin (by omega)] at this

end NistP.Cores.Pairs
