import Common.Tools.Product
/-! # Independent draws along a list and over a finite index

Two rules for products of distributions: the draw for one place of a list of independent draws may be made first, and the
draw for one index of a product over a finite type may be made again, or replaced, without touching the others. -/
noncomputable section
namespace GyreHelped.Layer
open Classical Function
open scoped ENNReal

section Lists
variable {α β : Type}

theorem mapM_nil' (f : α → PMF β) : ([] : List α).mapM f = PMF.pure [] := rfl

theorem mapM_cons' (f : α → PMF β) (a : α) (l : List α) :
    (a :: l).mapM f = (f a).bind fun b => (l.mapM f).map fun ys => b :: ys := by
  simp only [List.mapM_cons]
  rfl

theorem mapM_append' (f : α → PMF β) (l l' : List α) :
    (l ++ l').mapM f = (l.mapM f).bind fun xs => (l'.mapM f).map fun ys => xs ++ ys := by
  induction l with
  | nil =>
    rw [List.nil_append, mapM_nil', PMF.pure_bind]
    exact (PMF.map_id _).symm
  | cons a l ih =>
    rw [List.cons_append, mapM_cons', ih, mapM_cons', PMF.bind_bind]
    congr 1; funext b
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext xs
    simp only [Function.comp_def, PMF.map_comp]
    rfl

/-- The draw for place `n` may be made first. -/
theorem mapM_pick (f : α → PMF β) (l : List α) (n : ℕ) (hn : n < l.length) :
    l.mapM f = (f l[n]).bind fun b => ((l.take n).mapM f).bind fun xs =>
      ((l.drop (n + 1)).mapM f).map fun ys => xs ++ b :: ys := by
  conv_lhs => rw [← List.take_append_drop n l, List.drop_eq_getElem_cons hn, mapM_append']
  simp only [mapM_cons', PMF.map_bind, PMF.map_comp, Function.comp_def]
  exact PMF.bind_comm _ _ _

/-- A list of independent draws with one place replaced. -/
theorem mapM_set (f : α → PMF β) (l : List α) (n : ℕ) (hn : n < l.length) (a : α) :
    (l.set n a).mapM f = (f a).bind fun b => ((l.take n).mapM f).bind fun xs =>
      ((l.drop (n + 1)).mapM f).map fun ys => xs ++ b :: ys := by
  have hn' : n < (l.set n a).length := by simpa using hn
  rw [mapM_pick f (l.set n a) n hn']
  simp only [List.getElem_set_self, List.take_set_of_le (le_refl n)]
  congr 1; funext b; congr 1; funext xs
  rw [List.drop_set_of_lt (Nat.lt_succ_self n)]

/-- A list of independent draws with one more place at the end. -/
theorem mapM_concat (f : α → PMF β) (l : List α) (a : α) :
    (l ++ [a]).mapM f = (l.mapM f).bind fun xs => (f a).map fun b => xs ++ [b] := by
  rw [mapM_append', mapM_cons', mapM_nil']
  congr 1; funext xs
  simp only [PMF.map_bind, PMF.pure_map]
  rfl

end Lists

section Pi
variable {κ β : Type} [Fintype κ] [DecidableEq κ]
open Common.Subgaussian

/-- Independent draws, with one index drawn from its own law and the others fixed. -/
theorem pi_single (y : κ → β) (m : κ) (Q : PMF β) :
    pi (fun k => if k = m then Q else PMF.pure (y k)) = Q.map (update y m ·) := by
  ext z
  rw [pi_apply, PMF.map_apply, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ m), if_pos rfl]
  by_cases h : ∀ k ≠ m, z k = y k
  · have e : z = update y m (z m) := by
      funext k; by_cases hk : k = m
      · subst hk; simp
      · rw [update_of_ne hk]; exact h k hk
    have hp : ∏ k ∈ Finset.univ \ {m}, (if k = m then Q else PMF.pure (y k)) (z k) = 1 := by
      refine Finset.prod_eq_one fun k hk => ?_
      have hk' : k ≠ m := by simpa using hk
      rw [if_neg hk', PMF.pure_apply, if_pos (h k hk')]
    rw [hp, mul_one, tsum_eq_single (z m)]
    · rw [if_pos e]
    · intro b hb
      rw [if_neg]
      intro e'
      exact hb (by rw [e']; simp)
  · simp only [not_forall] at h
    obtain ⟨k, hk, hne⟩ := h
    rw [Finset.prod_eq_zero (i := k) (by simpa using hk) (by rw [if_neg hk, PMF.pure_apply, if_neg hne]), mul_zero]
    symm
    refine ENNReal.tsum_eq_zero.2 fun b => ?_
    rw [if_neg]
    intro e
    exact hne (by rw [e, update_of_ne hk])

/-- Independent draws with the law of one index replaced: draw all, then draw that index again from the new law. -/
theorem pi_update (P : κ → PMF β) (m : κ) (Q : PMF β) :
    pi (update P m Q) = (pi P).bind fun y => Q.map (update y m ·) := by
  have e : update P m Q = fun k => (P k).bind fun b => if k = m then Q else PMF.pure b := by
    funext k; by_cases hk : k = m
    · subst hk; simp
    · rw [update_of_ne hk]; simp [hk]
  rw [e, pi_bind]
  congr 1; funext y
  exact pi_single y m Q

/-- One index of independent draws may be drawn again. -/
theorem pi_redraw (P : κ → PMF β) (m : κ) : (pi P).bind (fun y => (P m).map (update y m ·)) = pi P := by
  rw [← pi_update]; simp

end Pi
end GyreHelped.Layer
