import Graupel.Moves.Proof.DealtSteps
/-! # A corruption acts on each run alone -/
noncomputable section
namespace Graupel.Reshare.Moves.Deal
open Classical Finset Function Common Common.Hop
variable {L : Line} (P : Digest × Party × Party → Point) (U : Dealer L → Blinds) (T : Table) (r : Record L) (m : Seat L) (s : Stock L)

theorem fit_noDraw (n : Digest) : NoDraw (s.fit T (call (R := Cell.Ans)) r m n) := by
  unfold Stock.fit
  split
  · trivial
  · dsimp only
    split
    · split
      · trivial
      · exact noDraw_map _ (noDraw_call _)
      · trivial
    · split <;> trivial
theorem shift_self (n T' j δ) : (s.shift n T' j δ).at n = (s.at n).shift T' j δ := by
  simp [Stock.shift, Stock.at, Part.shift, signed]
theorem shift_ne {n n' : Digest} (h : n' ≠ n) (T' j δ) : (s.shift n T' j δ).at n' = s.at n' := by
  simp [Stock.shift, Stock.at, h]
theorem fit_keeps (n : Digest) : (eval (tables P U) (s.fit T call r m n)).share = s.share ∧
    (eval (tables P U) (s.fit T call r m n)).lists = s.lists := by
  unfold Stock.fit
  split
  · exact ⟨rfl, rfl⟩
  · dsimp only
    split
    · split
      · exact ⟨rfl, rfl⟩
      · rw [eval_map]; exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    · split
      · rw [eval_pure]; split <;> exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
theorem fit_ne {n n' : Digest} (h : n' ≠ n) : (eval (tables P U) (s.fit T call r m n)).at n' = s.at n' := by
  unfold Stock.fit
  split
  · rfl
  · dsimp only
    split
    · split
      · rename_i y _ _ _ _ _ _
        cases y.dealt m.2 <;> simp [Stock.shift, Stock.at, h]
      · rw [eval_map]; exact shift_ne s h ..
      · rfl
    · split
      · rw [eval_pure]; split
        exacts [shift_ne s h .., rfl]
      · rfl
theorem fit_self (n : Digest) : (eval (tables P U) (s.fit T call r m n)).at n = (s.at n).fit U T r m n := by
  unfold Stock.fit Part.fit
  cases r.runs n with
  | none => rfl
  | some y =>
    have e : (s.at n).lists = s.lists n := rfl
    dsimp only
    rw [e]
    split
    · cases s.lists n with
      | none =>
        cases y.dealt m.2 with
        | none => rfl
        | some f => exact (congrArg (Stock.at · n) (eval_map ..)).trans (shift_self ..)
      | some l =>
        cases y.dealt m.2 with
        | none => simp [Stock.shift, Stock.at, Part.shift, signed]
        | some f =>
          simp only [Stock.shift, Stock.at, Part.shift, signed, eval_pure, update_self, true_and, Option.elim_some, Part.mk.injEq,
            Option.some.injEq]
          funext m' f'
          simp [update_apply, eq_comm]
    · cases s.lists n with
      | none => rfl
      | some l =>
        cases y.weights with
        | none => rfl
        | some w =>
          dsimp only
          rw [eval_pure]; split
          exacts [shift_self .., rfl]

theorem fall_noDraw : NoDraw (s.fall T (call (R := Cell.Ans)) r m) := by
  unfold Stock.fall
  induction r.names generalizing s with
  | nil => trivial
  | cons n l ih => rw [List.foldlM_cons]; exact noDraw_bind (fit_noDraw ..) ih
theorem fall_keeps : (eval (tables P U) (s.fall T call r m)).share = s.share ∧
    (eval (tables P U) (s.fall T call r m)).lists = s.lists := by
  unfold Stock.fall
  induction r.names generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons n l ih =>
    rw [List.foldlM_cons, eval_bind]
    exact ⟨(ih _).1.trans (fit_keeps ..).1, (ih _).2.trans (fit_keeps ..).2⟩
theorem fall_share : (eval (tables P U) (s.fall T call r m)).share = s.share := (fall_keeps ..).1
theorem fall_lists : (eval (tables P U) (s.fall T call r m)).lists = s.lists := (fall_keeps ..).2
theorem fold_at (n : Digest) (l : List Digest) (once : l.Nodup) :
    (eval (tables P U) (l.foldlM (Stock.fit T call r m) s)).at n = if n ∈ l then (s.at n).fit U T r m n else s.at n := by
  induction l generalizing s with
  | nil => rfl
  | cons k l ih =>
    obtain ⟨new, once⟩ := List.nodup_cons.1 once
    rw [List.foldlM_cons, eval_bind, ih _ once]
    by_cases e : n = k
    · subst e; rw [if_neg new, if_pos List.mem_cons_self, fit_self]
    · rw [fit_ne P U T r m s e]; simp only [List.mem_cons, e, false_or]
theorem fall_at (once : r.names.Nodup) (all : ∀ n, r.runs n ≠ none → n ∈ r.names) (n : Digest) :
    (eval (tables P U) (s.fall T call r m)).at n = (s.at n).fit U T r m n := by
  rw [Stock.fall, fold_at P U T r m s n _ once]
  split
  · rfl
  · rename_i h
    have : r.runs n = none := by_contra fun e => h (all n e)
    simp only [Part.fit, this]
end Graupel.Reshare.Moves.Deal
