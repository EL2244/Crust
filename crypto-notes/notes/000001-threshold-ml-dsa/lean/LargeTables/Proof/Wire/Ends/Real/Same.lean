import LargeTables.Proof.Wire.Ends.Real.Defs

/-! # Equal laws on tables that hold known cells -/
noncomputable section
namespace LargeTables.Wire.Ends.Real
open Common Common.KeyOnly Finset Function Classical
variable {p : Profile} {R : Rings p} {α β : Type} {T : Cells R}

theorem Grows.refl (T : Cells R) : Grows T T := fun _ _ e => e
theorem Grows.trans {T T' T'' : Cells R} (h : Grows T T') (h' : Grows T' T'') : Grows T T'' := fun c v e => h' c v (h c v e)
theorem grows_ro (c : Cell R) (T : Cells R) : ∀ r ∈ (ro Cell.law c T).support, Grows T r.2 := fun r hr z v e => by
  cases h : T c with
  | some w => rw [ro_some _ h, PMF.mem_support_pure_iff] at hr; rw [hr]; exact e
  | none =>
    rw [ro_none _ h, PMF.mem_support_map_iff] at hr
    obtain ⟨w, -, rfl⟩ := hr
    by_cases a : z = c
    · subst a; rw [h] at e; cases e
    · dsimp only; rw [update_of_ne a, e]
theorem grows_run (c : OnCells R α) (T : Cells R) : ∀ r ∈ (lawWith (ro Cell.law) c T).support, Grows T r.2 :=
  lawWith_inv (Inv := Grows T) (fun x s h r hr => h.trans (grows_ro x s r hr)) c (Grows.refl T)

namespace Same
theorem refl (c : OnCells R α) : Same T c c := fun _ _ => rfl
theorem of_eq {c c' : OnCells R α} (e : c = c') : Same T c c' := e ▸ refl c
theorem symm {c c' : OnCells R α} (h : Same T c c') : Same T c' c := fun T' g => (h T' g).symm
theorem trans {c c' c'' : OnCells R α} (h : Same T c c') (h' : Same T c' c'') : Same T c c'' := fun T' g => (h T' g).trans (h' T' g)
theorem grow {c c' : OnCells R α} (h : Same T c c') {T' : Cells R} (g : Grows T T') : Same T' c c' := fun T'' g' => h T'' (g.trans g')
theorem bind {c c' : OnCells R α} {f f' : α → OnCells R β} (h : Same T c c') (hf : ∀ a, Same T (f a) (f' a)) : Same T (c >>= f) (c' >>= f') :=
  fun T' g => by
    rw [lawWith_seq, lawWith_seq, h T' g]
    exact ext_mean fun φ => by
      rw [mean_bind, mean_bind]
      exact mean_congr _ fun r hr => by rw [hf r.1 r.2 (g.trans (grows_run c' T' r hr))]
theorem map {c c' : OnCells R α} (h : Same T c c') (f : α → β) : Same T (f <$> c) (f <$> c') := fun T' g => by
  rw [lawWith_map, lawWith_map, h T' g]
/-- A cell that the table holds. -/
theorem known {c : Cell R} {v : c.Val} (h : T c = some v) : Same T (cell c) (pure v) := fun T' g => by
  rw [cell, lawWith_call, ro_some _ (g c v h), lawWith_pure]
theorem ite {P : Prop} {_ : Decidable P} {c d c' d' : OnCells R α} (h : P → Same T c c') (h' : ¬ P → Same T d d') :
    Same T (if P then c else d) (if P then c' else d') := by split_ifs with e; exacts [h e, h' e]
theorem each {n : ℕ} {f f' : Fin n → OnCells R α} (h : ∀ i, Same T (f i) (f' i)) : Same T (each n f) (each n f') := by
  induction n with
  | zero => exact refl _
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => refl _
theorem each_pure {n : ℕ} {f : Fin n → OnCells R α} {v : Fin n → α} (h : ∀ i, Same T (f i) (pure (v i))) : Same T (Common.each n f) (pure v) := by
  induction n with
  | zero => exact of_eq (congrArg pure (Subsingleton.elim _ _))
  | succ n ih =>
    refine ((h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => refl _).trans (of_eq ?_)
    simp only [pure_bind, Fin.cons_self_tail]
    exact congrArg pure (Fin.cons_self_tail v)
/-- Code that gives a known value may be put in front. -/
theorem skip {c : OnCells R α} {v : α} (h : Same T c (pure v)) {f : α → OnCells R β} {d : OnCells R β} (k : Same T d (f v)) : Same T d (c >>= f) :=
  k.trans ((h.bind fun a => refl (f a)).trans (of_eq (pure_bind v f))).symm
end Same

end LargeTables.Wire.Ends.Real
