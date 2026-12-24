import RobustTools.Proof.BatchToStrict
/-! The layer with flags is a marked core that calls no hash for tallies or locks, so the hop to strict tallies and locks holds. -/
noncomputable section
namespace RobustTools.Proof.Batch
open Finset Function Classical Common
open SeedEngine (Setting parts residues)
open SeedEngine.Setting Extra
open scoped ENNReal
set_option linter.unusedSectionVars false
namespace Strict
variable {G : Setting} [G.Chosen] {E : Extra G} {α β : Type} {X : G.Profile} {M : G.Program → G.Matching}

section Marks
variable {Q : Type} {R : Q → Type} {up : (c : Plus G) → Prog Q R c.Ans} {redraw : (G.Table → Prop) → G.Program → E.Sim → Prog Q R G.Table}
theorem done_bad {s : Hy E} {p : Prog Q R (α × E.Sim × Prop)} (h : s.bad ∨ Leaves (fun r => r.2.2) p) :
    Leaves (fun r => r.2.bad) (doneH up s p) := by
  rcases h with (h | h) | h
  · exact ends_then _ fun _ => ends_bind (P := fun y : Lay E => y.2) (ends_then _ fun _ => ends_then _ fun _ => .inl h) fun _ h => .inl h
  · exact ends_then _ fun _ => ends_then _ fun _ => .inr (.inl h)
  · exact ends_bind h fun _ h => ends_then _ fun _ => .inr (.inr h)
theorem done_first {P : α → Prop} {s : Hy E} {p : Prog Q R (α × E.Sim × Prop)} (h : Leaves (fun r => P r.1) p) :
    Leaves (fun r => P r.1) (doneH up s p) := ends_bind h fun _ h => ends_then _ fun _ => h
theorem spoiled_ok (ok : Fine E X M) (P : G.Program) (v : G.View) (s : E.Sim) : (spoiledGoal X P v s).Ok := fun c t I e => by
  obtain ⟨w, -, e⟩ := Option.map_eq_some_iff.1 e
  cases h : s.shown v.rid with
  | some β => rw [h] at e; exact .inl (Prod.mk.inj e).2.symm
  | none =>
    rw [h] at e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    refine or_iff_not_imp_left.2 fun ne => (ok.least c).trans (SeedEngine.Proof.idealSize _ (Ideal.span _) ?_)
    exact fun z => ne (by rw [z]; rfl)
theorem fixed_ok (t : E.commits.Entry) : Committing.Goal.Ok (S := E.commits) fun c => some (t c, ⊥) :=
  fun _ _ _ e => .inl (Prod.mk.inj (Option.some.inj e)).2.symm
theorem closes_ok (ok : Fine E X M) (i : G.H) (u : Course G) (s : E.Sim) : Leaves (fun r => r.1.Ok) (closesH X M up redraw i u s) := by
  refine ends_ite (spoiled_ok ok _ _ _) (ends_then _ fun T => ?_)
  cases T with
  | none => exact fun _ _ _ e => nomatch e
  | some T => exact ends_then _ fun _ => ends_ite (fixed_ok _) (ends_any _ fun _ => spoiled_ok ok _ _ _)
end Marks

theorem marked (ok : Fine E X M) (redraw) : Marked (hyb X M (up₁ (E := E)) redraw) Hy.bad where
  fix _ _ _ h := ends_then _ fun _ => ends_map (done_bad (.inl h)) fun _ h => h
  draw _ _ h := done_bad (.inl h)
  start _ _ _ _ h := done_bad (.inl h)
  go _ _ _ h := done_bad (.inl h)
  reply _ _ _ _ h := done_bad (.inl h)
  goal _ _ _ _ _ _ _ _ h := done_bad (h.imp id fun h => ends_any _ fun _ => .inr (.inl h))
  finish _ _ _ h := ends_map (done_bad (.inl h)) fun _ h => h
  shows _ _ _ _ _ _ h := done_bad (.inl h)
  ok _ _ _ _ _ _ _ _ := done_first (ends_map (ends_ite (closes_ok ok _ _ _) (fixed_ok _)) fun _ h => h)

theorem quiet_up (c : Plus G) : Quiet (up₁ (E := E) c) := .call_zero rfl 0
theorem quiet_seq {p : Prog (Ask₁ E) (Ans₁ E) α} {f : α → Prog (Ask₁ E) (Ans₁ E) β} (h : Quiet p) (h' : ∀ a, Quiet (f a)) : Quiet (p >>= f) :=
  .bind h h'
theorem quiet_via (p : Prog G.Hash (Setting.Hash.Ans G) α) : Quiet (p.via fun z => up₁ (E := E) (.hash z)) := by
  induction p with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask x f ih => exact quiet_seq (quiet_up _) ih
theorem quiet_done {s : Hy E} {p : Prog (Ask₁ E) (Ans₁ E) (α × E.Sim × Prop)} (h : Quiet p) : Quiet (doneH up₁ s p) :=
  quiet_seq h fun _ => quiet_seq (quiet_seq (quiet_up _) fun _ => quiet_seq (quiet_up _) fun _ => trivial) fun _ => trivial
theorem quiet_grow (g j) (part : ℕ → G.K.Λ × G.K.Λ) (n : ℕ) : Quiet (grow (fun z => up₁ (E := E) (.hash z)) g j (fun k _ => pure (part k)) n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact quiet_seq ih fun _ => quiet_seq trivial fun _ => quiet_seq (quiet_up _) fun _ => trivial
theorem quiet_keep (i : G.H) (s : E.Sim) (o P) : Quiet (E := E) (keep up₁ i s o P) := by
  rcases o with _ | ⟨v, _ | m⟩
  · trivial
  · trivial
  · exact .map (.ite (.map (quiet_grow ..)) (.pure _ _))
theorem quiet_spoils (y rid T) (s : E.Sim) : Quiet (E := E) (spoilsH X M up₁ (truly peek₁) y rid T s) := by
  refine .ite trivial (quiet_seq (quiet_up _) fun o => ?_)
  rcases o with _ | ⟨car, priv⟩
  · trivial
  · exact quiet_seq (.map (.call_zero rfl 0)) fun _ => trivial
theorem quiet_closes (i u) (s : E.Sim) : Quiet (E := E) (closesH X M up₁ (truly peek₁) i u s) := by
  refine .ite trivial (quiet_seq (quiet_up _) fun T => ?_)
  cases T with
  | none => trivial
  | some T => exact quiet_seq (quiet_up _) fun _ => .ite trivial (.map (quiet_spoils ..))

theorem silent : Silent (hyb X M (up₁ (E := E)) (truly peek₁)) where
  fix _ _ _ := quiet_seq (quiet_up _) fun _ => .map (quiet_done trivial)
  draw _ _ := quiet_done (.map (quiet_up _))
  start _ _ _ _ := quiet_done (.map (quiet_up _))
  go _ _ _ := quiet_done (by
    split
    · exact .map (quiet_via _)
    · exact .ite trivial (quiet_seq (quiet_up _) fun _ => .map (quiet_keep ..))
    · trivial)
  reply _ _ _ _ := quiet_done (by
    split
    · exact .map (quiet_via _)
    · exact .ite trivial (quiet_seq (quiet_up _) fun _ => .map (quiet_keep ..))
    · trivial)
  goal _ _ _ _ _ _ _ _ := quiet_done (.map (.ite (quiet_closes ..) trivial))
  finish _ _ _ := .map (quiet_done (by
    split
    · exact .ite (.map (quiet_up _)) trivial
    · trivial))
  result _ _ _ := quiet_up _
  shows _ _ _ _ _ _ := quiet_done (quiet_seq (quiet_seq (quiet_up _) fun T => by
    cases T with
    | none => trivial
    | some T => exact quiet_spoils (M := M) ..) fun _ => .map (.sample _ _))
end Strict

theorem hopStrict : HopStrict := fun _ _ _ _ _ ok _ A _ hg _ hN => Strict.strict_le (Strict.marked ok _) Strict.silent A hg hN _

end RobustTools.Proof.Batch
