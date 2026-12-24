import RobustTables.Proof.Coded.TidyLin

/-! # One form for statements and parts -/
noncomputable section
namespace RobustTables
open Finset Function RobustTools
set_option linter.unusedSectionVars false
namespace Coded.Tidy

/-! ## Rows and statements -/
section Rows
variable {W K η : Type} [CommRing K] [DecidableEq W] [DecidableEq K] (rank : W → ℕ) (pt : η → W → K)
theorem map_of_map {α β γ : Type} {f : α → β} {g : α → γ} (k : ∀ a a', f a = f a' → g a = g a') :
    ∀ {l l' : List α}, l.map f = l'.map f → l.map g = l'.map g
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l, a' :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨k _ _ h.1, map_of_map k h.2⟩
theorem read_tidy (q : Row W K) : (q.each (·.tidy rank)).read pt = q.read pt := by
  simp only [Row.each, Row.read, List.map_map, comp_def, eval_tidy]
theorem each_tidy (q : Row W K) : (q.each (·.tidy rank)).each (·.tidy rank) = q.each (·.tidy rank) := by
  simp only [Row.each, List.map_map, comp_def, tidy_tidy]
theorem lin_of_read (inj : Injective rank) (onto : Surjective pt) {a a' : Lin W K} (h : (fun v => a.eval (pt v)) = fun v => a'.eval (pt v)) :
    a.tidy rank = a'.tidy rank := tidy_of_eval rank inj (funext fun u => by obtain ⟨v, rfl⟩ := onto u; exact congrFun h v)
theorem row_of_read (inj : Injective rank) (onto : Surjective pt) (q q' : Row W K) (h : q.read pt = q'.read pt) :
    q.each (·.tidy rank) = q'.each (·.tidy rank) := by
  simp only [Row.read, Quad.mk.injEq] at h
  simp only [Row.each, Row.mk.injEq]
  refine ⟨map_of_map (fun y y' e => ?_) h.1, lin_of_read rank pt inj onto h.2⟩
  simp only [Prod.mk.injEq] at e ⊢
  exact ⟨lin_of_read rank pt inj onto e.1, lin_of_read rank pt inj onto e.2⟩
theorem sheet_read (x : Sheet W K) : (x.tidy rank).read pt = x.read pt := by
  simp only [Sheet.tidy, Sheet.read, List.map_map, comp_def, read_tidy]
theorem sheet_tidy (x : Sheet W K) : (x.tidy rank).tidy rank = x.tidy rank := by
  simp only [Sheet.tidy, List.map_map, comp_def, each_tidy]
theorem sheet_of_read (inj : Injective rank) (x x' : Sheet W K) (h : x.read id = x'.read id) : x.tidy rank = x'.tidy rank := by
  simp only [Sheet.read, Claim.mk.injEq] at h
  simp only [Sheet.tidy, Sheet.mk.injEq]
  refine ⟨map_of_map (row_of_read rank id inj surjective_id) h.1, h.2.1, map_of_map (row_of_read _ _ ?_ fun u => ?_) h.2.2.1, h.2.2.2⟩
  · rintro (a | a) (b | b) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
    · rw [inj (by omega : rank a = rank b)]
    · omega
    · omega
    · rw [(by omega : a = b)]
  · exact ⟨(u ∘ .inl, u ∘ .inr), Sum.elim_comp_inl_inr u⟩
end Rows

/-! ## Lists with no zero at the end -/
section Trim
variable {K : Type} [CommRing K] [DecidableEq K]
theorem trim_trim (l : List K) : trim (trim l) = trim l := List.rdropWhile_idempotent _ _
theorem length_trim (l : List K) : (trim l).length ≤ l.length := (List.rdropWhile_prefix _ l).length_le
theorem trim_concat (l : List K) (x : K) : trim (l ++ [x]) = if x = 0 then trim l else l ++ [x] := by
  simp only [trim, List.rdropWhile_concat, decide_eq_true_eq]
theorem getD_trim (l : List K) (m : ℕ) : (trim l).getD m 0 = l.getD m 0 := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [trim_concat]
    split_ifs with h
    · subst h
      rw [ih]
      by_cases c : m < l.length
      · rw [List.getD_append _ _ _ _ c]
      · rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_default _ _ (by omega)]
        rcases m - l.length with _ | k <;> simp
    · rfl
theorem trim_zeros (l : List K) (k : ℕ) : trim (l ++ List.replicate k 0) = trim l := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ', ← List.append_assoc, trim_concat, if_pos rfl, ih]
theorem last_of_trim {l : List K} (h : trim l = l) : l.getLast? ≠ some 0 := fun e => by
  obtain ⟨l', rfl⟩ := List.getLast?_eq_some_iff.1 e
  rw [trim_concat, if_pos rfl] at h
  have := length_trim l'
  rw [h] at this
  simp at this
theorem range_getD (l : List K) {n : ℕ} (h : l.length ≤ n) : (List.range n).map (l.getD · 0) = l ++ List.replicate (n - l.length) 0 := by
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  rw [List.getElem_map, List.getElem_range, List.getElem_append]
  split_ifs with c
  · exact List.getD_eq_getElem _ _ c
  · rw [List.getD_eq_default _ _ (by omega), List.getElem_replicate]
/-- A list whose last entry is not `d` follows from its entries with `d` behind them. -/
theorem of_getD {α : Type} (d : α) {l l' : List α} (h : l.getLast? ≠ some d) (h' : l'.getLast? ≠ some d) (e : ∀ m, l.getD m d = l'.getD m d) : l = l' := by
  have short {l l' : List α} (h' : l'.getLast? ≠ some d) (e : ∀ m, l.getD m d = l'.getD m d) : l'.length ≤ l.length := by
    by_contra c
    have := e (l'.length - 1)
    rw [List.getD_eq_default _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    exact h' (by rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega), ← this])
  refine List.ext_getElem (le_antisymm (short h fun m => (e m).symm) (short h' e)) fun i h₁ h₂ => ?_
  have := e i
  rwa [List.getD_eq_getElem _ _ h₁, List.getD_eq_getElem _ _ h₂] at this
theorem marked [Nontrivial K] {l l' : List K}
    (e : ∀ m, l.getD m (if l.getLast? = some 0 then 1 else 0) = l'.getD m (if l'.getLast? = some 0 then 1 else 0)) : l = l' := by
  have far := e (l.length + l'.length)
  rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)] at far
  by_cases a : l.getLast? = some 0 <;> by_cases b : l'.getLast? = some 0 <;> simp only [a, b, if_true, if_false] at e far
  · exact of_getD 1 (by rw [a]; simp) (by rw [b]; simp) e
  · exact absurd far one_ne_zero
  · exact absurd far zero_ne_one
  · exact of_getD 0 a b e
end Trim
open Classical in
theorem mark_eq {G : Checks} (e : Part G) (h : ∀ c, trim (e c) = e c) : e.mark = e.read := by
  funext c m
  simp only [Part.mark, Part.read]
  rw [if_neg (last_of_trim (h c))]
theorem mark_injective (G : Checks) : Injective (Part.mark (G := G)) := fun e e' h => funext fun c => by
  classical
  refine marked fun m => ?_
  have := congrFun (congrFun h c) m
  simp only [Part.mark] at this
  convert this
end Coded.Tidy
open Coded

open Classical in
theorem codedForms : CodedForms :=
  ⟨fun _ _ _ rank x x' => ⟨Tidy.sheet_read rank id x, Tidy.sheet_tidy rank x, fun inj => Tidy.sheet_of_read rank inj x x'⟩,
    fun G => ⟨Tidy.mark_injective G, Tidy.mark_eq⟩⟩

end RobustTables
