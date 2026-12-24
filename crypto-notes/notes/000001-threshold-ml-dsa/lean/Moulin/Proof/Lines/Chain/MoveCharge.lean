import Common.Hops.Proof.Basic
import Moulin.Proof.Lines.Chain.MoveRows
import Moulin.Proof.Lines.Chain.Plan
open Common.Hop
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Chain.Move
open Classical Finset Function Shared.Games Common Moulin.Proof.Lines.Box Shared.Gauss.Core
open Shared.Gauss (times conj)
open scoped ENNReal
variable (C : Caps) (a : ℝ) (g : (z : Ora) → z.Ans)

def cost (s1 : Vec 5 ℤ) (x : Run) : ℝ := match x.Xi, x.ω with
  | none, none => lam a * norm2 s1
  | none, some ω => Real.log (psibar a) - lam a * rows (g (.tie x.rid ω)) s1
  | some _, _ => Real.log (psibar a)
def charge (k : KeyState) : ℝ := if Passes k.cls.row k.s then (k.runs.map fun b => cost a g k.s.1 b.2).sum else 0
def Fine (k : KeyState) : Prop := (k.runs.map Prod.fst).Nodup ∧ k.runs.length ≤ C.resharings + 1
def mixed (x : Step) (k : KeyState) : X (Option (x.Value × KeyState)) :=
  if Passes k.cls.row k.s then ideal C .tested x k else ideal C .moved x k
def Kept {β : Type} (k : KeyState) (r : Option (β × KeyState)) : Prop :=
  ∀ y ∈ r, y.2.cls = k.cls ∧ y.2.s = k.s ∧ (Fine C k → Fine C y.2)
variable {C a g}

theorem support_leaves {Z β : Type} {V : Z → Type} (g : (z : Z) → V z) {P : β → Prop} {p : Prog Z V β} (h : Leaves P p) :
    ∀ r ∈ (fixed g p).support, P r := by
  induction p with
  | ret b => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw q k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (h b) r hb
  | ask z k ih => exact ih _ (h _)

theorem self_zero (c : Fin 256 → ℤ) : times c (conj c) 0 = ∑ k, c k ^ 2 := by
  rw [times, ← Equiv.sum_comp (Equiv.neg (Fin 256)) fun k => c k ^ 2]
  refine sum_congr rfl fun e _ => ?_
  by_cases h : e = 0
  · subst h; simp [conj, sq]
  · have : ¬ e ≤ 0 := fun l => h (le_antisymm l (Fin.zero_le _))
    simp [conj, h, this, sq]
theorem sum_parts {n : ℕ} (v : Vec n ℤ) : ∑ j, times (part v j) (conj (part v j)) 0 = ∑ i, v i ^ 2 := by
  simp only [self_zero, part]
  rw [← Fintype.sum_prod_type' fun j k => v (finProdFinEquiv (j, k)) ^ 2]
  exact Equiv.sum_comp finProdFinEquiv fun i => v i ^ 2
theorem sq_le_gram (r : Row) (h : 0 < r.sc1) (s : Pair) : ∑ i, s.1 i ^ 2 ≤ gram' r s 0 := by
  refine Int.le_ediv_of_mul_le (by positivity) ?_
  rw [gram, paired, sum_parts, sum_parts, mul_comm]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _))
theorem norm2_le {cls : Class} {s : Pair} (h : Passes cls.row s) : norm2 s.1 ≤ 250040 := by
  have c : 0 < cls.row.sc1 ∧ cls.row.cap0 ≤ 250040 := by
    rcases Class.stock_cases cls with ⟨w, d, e⟩ | ⟨w, d, e⟩ <;> rw [e] <;> simp [Class.stock]
  have : ∑ i, s.1 i ^ 2 ≤ 250040 := ((sq_le_gram _ c.1 s).trans h.1).trans (by exact_mod_cast c.2)
  unfold norm2; exact_mod_cast this

theorem keys_put (k : KeyState) (j : ℕ) (x : Run) : (k.put j x).runs.map Prod.fst = k.runs.map Prod.fst := by
  simp only [KeyState.put, List.map_map]
  exact List.map_congr_left fun b _ => by by_cases h : b.1 = j <;> simp [h]
theorem fine_put {k : KeyState} (j : ℕ) (x : Run) (h : Fine C k) : Fine C (k.put j x) :=
  ⟨keys_put k j x ▸ h.1, by simpa [KeyState.put] using h.2⟩
theorem fine_add {k : KeyState} {j : ℕ} (x : Run) (n : k.runs.lookup j = none) (l : k.runs.length ≤ C.resharings)
    (h : Fine C k) : Fine C { k with runs := k.runs ++ [(j, x)] } := by
  refine ⟨?_, by simpa using l⟩
  rw [List.lookup_eq_none_iff] at n
  simp only [List.map_append, List.map_cons, List.map_nil]
  refine List.nodup_append.2 ⟨h.1, by simp, fun i hi i' hi' e => ?_⟩
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
  simpa [← List.mem_singleton.1 hi', e] using n b hb
theorem sum_put (f : Run → ℝ) {j : ℕ} {x : Run} (x' : Run) : ∀ {l : List (ℕ × Run)}, (l.map Prod.fst).Nodup →
    l.lookup j = some x →
    ((l.map fun b => if b.1 = j then (j, x') else b).map fun b => f b.2).sum = (l.map fun b => f b.2).sum - f x + f x'
  | [], _, h => by simp at h
  | (i, y) :: l, n, h => by
    rw [List.map_cons, List.nodup_cons] at n
    by_cases e : i = j
    · subst e
      obtain rfl : y = x := by simpa using h
      have : (l.map fun b => if b.1 = i then (i, x') else b) = l := by
        conv_rhs => rw [← List.map_id l]
        exact List.map_congr_left fun b hb => if_neg fun e : b.1 = i => n.1 (List.mem_map.2 ⟨b, hb, e⟩)
      simp only [List.map_cons, if_true, this, List.sum_cons]; ring
    · have e' : (j == i) = false := by simpa using fun x => e x.symm
      rw [List.lookup_cons, e'] at h
      simp only [List.map_cons, if_neg e, List.sum_cons, sum_put f x' n.2 h]; ring
theorem charge_put {k : KeyState} (p : Passes k.cls.row k.s) (h : Fine C k) {j : ℕ} {x : Run} (x' : Run)
    (l : k.runs.lookup j = some x) : charge a g k - charge a g (k.put j x') = cost a g k.s.1 x - cost a g k.s.1 x' := by
  have := sum_put (cost a g k.s.1) x' h.1 l
  simp only [charge, KeyState.put, p, if_true, this]; ring
theorem kept_none {β : Type} (k : KeyState) : Kept C k (none : Option (β × KeyState)) := fun _ h => nomatch h
theorem kept_some {β : Type} {k k' : KeyState} (b : β) (h : k'.cls = k.cls ∧ k'.s = k.s ∧ (Fine C k → Fine C k')) :
    Kept C k (some (b, k')) := fun _ e => by obtain rfl := Option.mem_some_iff.1 e; exact h
theorem kept (m : Form) (x : Step) (k : KeyState) : Leaves (Kept C k) (ideal C m x k) := by
  have all {β γ : Type} {P : γ → Prop} (p : X β) {f : β → X γ} (h : ∀ b, Leaves P (f b)) : Leaves P (p >>= f) :=
    leaves_bind (leaves_true p) fun b _ => h b
  cases x with
  | publish =>
    simp only [ideal]; split
    · exact all _ fun _ => all _ fun _ => kept_some _ ⟨rfl, rfl, id⟩
    · exact kept_none k
  | use u =>
    simp only [ideal, step]; split
    · exact leaves_map _ fun | none => kept_none k | some _ => kept_some _ ⟨rfl, rfl, id⟩
    · exact kept_none k
  | mask j rid =>
    simp only [ideal, step, moves]; split_ifs with _ h h
    · exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_add _ h.1 h.2.1⟩
    · exact kept_none k
    · exact all _ fun _ => kept_some _ ⟨rfl, rfl, fine_add _ h.1 h.2.1⟩
    · exact kept_none k
  | seed j =>
    simp only [ideal, step, moves]; split_ifs <;> split
    all_goals first | exact kept_none k | exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
  | sums j =>
    simp only [ideal, step, moves]; split_ifs <;> split
    · exact leaves_map _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
    · exact kept_none k
    · exact all _ fun _ => all _ fun _ => kept_some _ ⟨rfl, rfl, fine_put _ _⟩
    · exact kept_none k
theorem charge_le (ha : 1 < a) (hb : a ≤ 2 ^ 16) {k : KeyState} (h : Fine C k) :
    charge a g k ≤ (1 + C.resharings) * Real.log (psibar a) := by
  have L := Real.log_nonneg (one_le_psibar ha hb)
  unfold charge; split_ifs with p
  · refine (List.sum_le_card_nsmul _ (Real.log (psibar a)) fun y hy => ?_).trans ?_
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hy
      unfold cost; split
      · exact (Real.le_log_iff_exp_le (by linarith [one_le_psibar ha hb])).2 (exp_le_psibar ha hb (norm2_le p))
      · exact sub_le_self _ (mul_nonneg (lam_pos ha).le (rows_nonneg ..))
      · rfl
    · rw [List.length_map, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by rw [add_comm]; exact_mod_cast h.2) L
  · positivity
end Moulin.Proof.Lines.Chain.Move
