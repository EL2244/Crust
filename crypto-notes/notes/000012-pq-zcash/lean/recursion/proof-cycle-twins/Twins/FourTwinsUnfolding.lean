import Twins.BothBindingsCount
import Twins.BudgetRows
/-! The unfolding theorem for the four twins. The term for step anchors stands on its own. -/
open Classical
namespace LazyTwins.Sys
variable {T : Ty} {S : Sys T} {b : Com T} {D D0 : L T} {nJ : ℕ}
/-- Q bounds the entries in classes up to and with the first event -/
def SpentBoth {α} (S : Sys T) (b : Com T) (P : P T α) (D0 : L T) (Q : ℕ) : Prop :=
  ∀ r E, Ends P D0 r E → ∀ D, D <:+ E → Free (S.EvBoth b) D.tail → S.size D ≤ Q
theorem regd_le (hJ : ∀ i m U, (b.cand i m U).length ≤ nJ) : (S.regd b D).length ≤ nJ * S.size D := by
  induction D with
  | nil => simp [regd]
  | cons p D ih =>
    simp only [regd, List.length_append, size, List.countP_cons] at ih ⊢
    have := List.length_filterMap_le (fun x : T.Id × T.Rec => (S.pairs x.1 x.2).find? fun q => get D q.1 = none)
      (((S.parse p.1).map (S.cands b (S.find D))).getD [])
    unfold fresh
    cases e : S.parse p.1 with
    | none => simp only [Option.map_none, Option.getD_none, List.filterMap_nil, List.length_nil, Nat.mul_add]; omega
    | some x =>
      have l : (S.cands b (S.find D) x).length ≤ nJ := by
        unfold cands
        split
        · split
          · simp only; split_ifs
            · rw [List.length_map]; exact hJ _ _ _
            · simp
          · simp
        · simp
      simp only [e, Option.map_some, Option.getD_some] at this ⊢
      rw [if_pos (by simpa [cls_parse e] using cls_free x), Nat.mul_add]; omega
variable [Fintype T.V] [Nonempty T.V] {α : Type} {P : P T α} {p : ℝ} {k q n Q : ℕ}
/-- **The event-bound term for lists** of step anchors: J Q p. -/
theorem rowAnchor (p0 : 0 ≤ p) (ok : ∀ x, dens (S.ok x) ≤ p) (hJ : ∀ i m U, (b.cand i m U).length ≤ nJ)
    (f : Free (S.AnchorPair b) D0) : pr P D0 (S.Hits (S.AnchorPair b) Q) ≤ nJ * Q * p := by
  refine row (fun D => ((S.regd b D).map fun y => if get D y.1 = none then 0 else p).sum) (fun D c v g => ?_)
    (fun D h => ⟨List.sum_nonneg fun x m => ?_, ?_⟩) f
  · have h := dens_list (S.fresh b D c ++ S.regd b D) (fun y w => y.1 = c ∧ S.ok y.2 w)
      (fun y => if y.1 = c then p else 0) fun y _ => by
        split_ifs with e
        exacts [(dens_mono fun _ a => a.2).trans (ok _), (dens_false fun _ a => e a.1).le]
    refine (add_le_add le_rfl h).trans ?_
    simp only [regd, List.map_append, List.sum_append]
    rw [add_left_comm, ← List.sum_map_add]
    refine add_le_add (List.sum_le_sum fun y _ => ?_) (List.sum_le_sum fun y _ => ?_) <;> by_cases e : c = y.1
    · simp [get, e]
    · rw [if_neg (Ne.symm e)]; split_ifs <;> linarith
    · simp [get, ← e, g]
    · simp [get, e, Ne.symm e]
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; split_ifs <;> linarith
  · refine (List.sum_le_card_nsmul _ p fun x m => ?_).trans ?_
    · obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; split_ifs <;> linarith
    · rw [List.length_map, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ p0
      exact_mod_cast (regd_le hJ).trans (Nat.mul_le_mul_left _ h)
variable {J : Type} [Fintype J] {fam : T.PD → J} {εf : ℝ} {ε : J → ℝ} {t : J → ℕ} {a : ℕ}
/-- **The event bound** for the four twins. -/
theorem eventBoth_le (R : S.RareRows fam p ε t εf a) (hJ : ∀ i m U, (b.cand i m U).length ≤ nJ) (f : Free (S.EvBoth b) D0)
    (s : S.SpentBoth b P D0 Q) : pr P D0 (fun E => ¬ Free (S.EvBoth b) E) ≤ kapRows p ε t εf a Q + nJ * Q * p :=
  (pr_mono fun r E e n => (first_event n).imp fun D a => ⟨a.1, s r E e D a.1 a.2.1, a.2.2⟩).trans
    (shows_or (fun _ _ _ => Iff.rfl) f (fun f => budget_bound R P f Q) (rowAnchor ((dens_nonneg _).trans (R.dg S.zero)) R.ok hJ))
/-- **The unfolding theorem**, any caller. -/
theorem four_any (H : S.SoundBoth b) (R : S.RareRows fam p ε t εf a) (hJ : ∀ i m U, (b.cand i m U).length ≤ nJ)
    (K : S.Keys D0) (f : Free (S.EvBoth b) D0) (s : S.SpentBoth b P D0 Q) :
    pr P D0 (fun E => ¬ S.AlwaysBoth b (S.AccBoth b) D0 E) ≤ kapRows p ε t εf a Q + nJ * Q * p :=
  (pr_mono fun _ _ _ n f => n (alwaysBoth H K f)).trans (eventBoth_le R hJ f s)
/-- The same with no verifier of lists: Check accepts and the log shows the tables' calls. -/
theorem log_only (H : S.SoundBoth b) (R : S.RareRows fam p ε t εf a) (hJ : ∀ i m U, (b.cand i m U).length ≤ nJ)
    (K : S.Keys D0) (f : Free (S.EvBoth b) D0) (s : S.SpentBoth b P D0 Q) :
    pr P D0 (fun E => ¬ S.AlwaysBoth b (S.AccC b) D0 E) ≤ kapRows p ε t εf a Q + nJ * Q * p :=
  (pr_mono fun _ _ _ n f => n (alwaysC H K f)).trans (eventBoth_le R hJ f s)
omit [Fintype T.V] [Nonempty T.V] in
theorem spentBoth (H : S.SoundBoth b) (K : S.Keys D0) (hk : S.Adds k) {W : WorldMemo T} {M} (w : W.Bound q n)
    (hQ : S.size D0 + q + n * (k + 1) ≤ Q) : S.SpentBoth b (W.prog S b M) D0 Q :=
  fun _ _ x _ s f => (world_paysBoth H hk W w K x s f).trans hQ
end LazyTwins.Sys
