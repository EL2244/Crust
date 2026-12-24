import RobustTables.Statement.Coded.Forms

/-! # The tidy form of an affine form -/
noncomputable section
namespace RobustTables.Coded.Tidy
open Finset Function
set_option linter.unusedSectionVars false
variable {W K : Type} [CommRing K] [DecidableEq W] [DecidableEq K] (rank : W → ℕ) (a a' : Lin W K)

/-- The wires of a form, each once and in order. -/
def wires : List W := (a.terms.map (·.2)).dedup.mergeSort fun y y' => rank y ≤ rank y'
/-- The wires of the tidy form. -/
def used : List W := (wires rank a).filter fun y => a.coeff y ≠ 0
theorem wires_perm : (wires rank a).Perm (a.terms.map (·.2)).dedup := List.mergeSort_perm _ _
theorem wires_nodup : (wires rank a).Nodup := (wires_perm rank a).nodup_iff.2 (List.nodup_dedup _)
theorem mem_wires {y : W} : y ∈ wires rank a ↔ y ∈ a.terms.map (·.2) := (wires_perm rank a).mem_iff.trans List.mem_dedup
theorem wires_sorted : (wires rank a).Pairwise fun y y' => rank y ≤ rank y' := by
  have := List.pairwise_mergeSort (le := fun y y' : W => decide (rank y ≤ rank y')) (fun a b c h h' => by simp at *; omega)
    (fun a b => by simp; omega) (a.terms.map (·.2)).dedup
  simpa [wires] using this
theorem coeff_zero {y : W} (h : y ∉ a.terms.map (·.2)) : a.coeff y = 0 := by
  refine List.sum_eq_zero fun k hk => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hk
  exact if_neg fun e => h (List.mem_map.2 ⟨x, hx, e⟩)
theorem mem_used {y : W} : y ∈ used rank a ↔ a.coeff y ≠ 0 := by
  simp only [used, List.mem_filter, mem_wires, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨by_contra fun n => h (coeff_zero a n), h⟩⟩
theorem used_nodup : (used rank a).Nodup := (wires_nodup rank a).filter _
theorem used_sorted : (used rank a).Pairwise fun y y' => rank y ≤ rank y' := (wires_sorted rank a).filter _
theorem tidy_eq : a.tidy rank = ⟨a.const, (used rank a).map fun y => (a.coeff y, y)⟩ := by
  simp only [Lin.tidy, used, wires, List.filter_map]
  rfl
theorem sum_terms (s : Finset W) (u : W → K) (l : List (K × W)) (h : ∀ x ∈ l, x.2 ∈ s) :
    (l.map fun y => y.1 * u y.2).sum = ∑ y ∈ s, (l.map fun x => if x.2 = y then x.1 else 0).sum * u y := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib, ← ih fun y e => h y (.tail _ e), ite_mul, zero_mul, sum_ite_eq,
      if_pos (h x (.head _))]
theorem eval_tidy (u : W → K) : (a.tidy rank).eval u = a.eval u := by
  rw [tidy_eq, Lin.eval, Lin.eval, sum_terms (wires rank a).toFinset u a.terms fun x hx => by
    rw [List.mem_toFinset, mem_wires]; exact List.mem_map_of_mem hx]
  simp only [List.map_map, comp_def]
  rw [← List.sum_toFinset _ (used_nodup rank a)]
  congr 1
  refine sum_subset (fun y hy => ?_) fun y _ hy => ?_
  · rw [List.mem_toFinset] at hy ⊢; exact List.mem_of_mem_filter hy
  · rw [List.mem_toFinset, mem_used, not_not] at hy
    rw [hy, zero_mul]
omit [DecidableEq K] in
theorem eval_zero : a.eval 0 = a.const := by simp [Lin.eval]
omit [DecidableEq K] in
theorem eval_single (y : W) : a.eval (Pi.single y 1) = a.const + a.coeff y := by
  simp only [Lin.eval, Lin.coeff, Pi.single_apply, mul_ite, mul_one, mul_zero]
omit [DecidableEq K] in
theorem of_eval {a a' : Lin W K} (h : a.eval = a'.eval) : a.const = a'.const ∧ a.coeff = a'.coeff := by
  have c : a.const = a'.const := by rw [← eval_zero, ← eval_zero, h]
  refine ⟨c, funext fun y => ?_⟩
  have := congrFun h (Pi.single y 1)
  rwa [eval_single, eval_single, c, add_right_inj] at this
theorem coeff_tidy : (a.tidy rank).coeff = a.coeff := (of_eval (funext (eval_tidy rank a))).2
theorem tidy_tidy : (a.tidy rank).tidy rank = a.tidy rank := by
  have w : wires rank (a.tidy rank) = used rank a := by
    have : (a.tidy rank).terms.map (·.2) = used rank a := by rw [tidy_eq]; simp [comp_def]
    rw [wires, this, (used_nodup rank a).dedup]
    exact List.mergeSort_of_pairwise (by simpa using used_sorted rank a)
  have v : used rank (a.tidy rank) = used rank a := by
    rw [used, w, coeff_tidy]
    exact List.filter_eq_self.2 fun y hy => by simpa using (mem_used rank a).1 hy
  rw [tidy_eq rank (a.tidy rank), v, coeff_tidy, tidy_eq rank a]
theorem tidy_of_eval (inj : Injective rank) {a a' : Lin W K} (h : a.eval = a'.eval) : a.tidy rank = a'.tidy rank := by
  obtain ⟨c, d⟩ := of_eval h
  have : used rank a = used rank a' := by
    refine List.Perm.eq_of_pairwise (fun x y _ _ e e' => inj (le_antisymm e e')) (used_sorted rank a) (used_sorted rank a') ?_
    exact (List.perm_ext_iff_of_nodup (used_nodup rank a) (used_nodup rank a')).2 fun y => by rw [mem_used, mem_used, d]
  rw [tidy_eq, tidy_eq, this, c, d]

end RobustTables.Coded.Tidy
