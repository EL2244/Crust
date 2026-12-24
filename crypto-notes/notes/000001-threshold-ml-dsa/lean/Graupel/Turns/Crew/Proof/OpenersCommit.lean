import Graupel.Turns.Crew.Proof.OpenersStep
/-! # Graupel by turns: the step that draws the openers, with the openers held by name -/
noncomputable section
namespace Graupel.Turns.Crew.Hidden
open Classical Finset Function Common Common.Hop
variable {E : Evaluator} {nm : Name → Opener} {a a' : (x : Call E) → x.Ans} {i : Party}

def NoCommit : Call E → Prop | .oracle (.wCommit ..) => False | _ => True
/-- The answers a' differ from a only at openers, and they make each commitment at the named opener. -/
structure Commits (nm : Name → Opener) (i : Party) (a a' : (x : Call E) → x.Ans) : Prop where
  same : ∀ c, NoName c → NoCommit c → a' c = a c
  name : ∀ s x, a (.prf i (.coins i s .wOpener x)) = nm (i, x.view, x.attempt)
  commit : ∀ rid k j o, a' (.oracle (.wCommit rid k j o)) = a (.oracle (.wCommit rid k j (nm (j, rid, k))))
theorem Commits.eval_eq (h : Commits nm i a a') {α : Type} {p : Graupel.Code E α} (u : Only (fun c => NoName c ∧ NoCommit c) p) :
    eval a' p = eval a p := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact ih _ (u _)
  | ask x k ih => rw [eval_ask, eval_ask, h.same x u.1.1 u.1.2]; exact ih _ (u.2 _)
theorem Commits.commitW {p : Secrets} (h : Commits nm p.id a a') (S string rid k) (b : E.Block) :
    eval a (commitW p S string rid k b) =
      (named nm p.id rid k (eval a' (commitW p S string rid k b)).1, (eval a' (commitW p S string rid k b)).2) := by
  have c (u : Use) (x) (ne : NoName (E := E) (.prf p.id (.coins p.id string u x))) :
      eval a' (coins (E := E) p string u x) = eval a (coins p string u x) := h.same _ ne trivial
  have pad : eval a' (pad (E := E) p S .w ⟨rid, k, 0⟩) = eval a (pad p S .w ⟨rid, k, 0⟩) :=
    h.eval_eq (only_pad fun _ _ => ⟨trivial, trivial⟩)
  have name : eval a (coins (E := E) p string .wOpener ⟨rid, k, 0⟩) = nm (p.id, rid, k) := h.name ..
  have commit (o) : eval a' (oracle (E := E) (.wCommit rid k p.id o)) = eval a (oracle (.wCommit rid k p.id (nm (p.id, rid, k)))) :=
    h.commit ..
  unfold Graupel.commitW
  simp only [eval_bind, eval_pure, c .wideNoise _ trivial, c .narrowNoise _ trivial, pad, commit]
  rw [name]
  rfl
theorem eval_forEach {β γ : Type} {n : ℕ} (L : Fin n → Option β) (f : Fin n → β → Graupel.Code E γ) :
    eval a (forEach L f) = fun k => (L k).map fun v => eval a (f k v) := by
  rw [forEach, eval_each]; funext k; cases L k
  exacts [rfl, eval_map ..]
variable {s : State E} {r : ℕ} {t string tid own L}
theorem noDraw_commit (run : s.run r = .coinOpened t string tid own L) (o) : NoDraw (Graupel.step s r (.coinOpeners o)) := by
  have coin (p s u x) : NoDraw (coins (E := E) p s u x) := noDraw_call _
  have cond {α : Type} {c : Prop} {_ : Decidable c} {p q : Graupel.Code E α} (h : NoDraw p) (h' : NoDraw q) : NoDraw (ite c p q) := by
    split_ifs <;> assumption
  have commit (p S string rid k) (b : E.Block) : NoDraw (commitW p S string rid k b) :=
    noDraw_bind (coin _ _ _ _) fun _ => noDraw_bind (coin _ _ _ _) fun _ => noDraw_bind (noDraw_map _ (noDraw_each fun _ => cond (noDraw_call _) trivial))
      fun _ => noDraw_bind (coin _ _ _ _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
  unfold Graupel.step
  simp only [run]
  refine cond trivial (noDraw_bind (noDraw_map _ (noDraw_each fun _ => cond (noDraw_map _ (noDraw_call _)) trivial)) ?_)
  rintro (_ | _)
  · trivial
  refine noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_mapM (fun b => noDraw_call (Call.hash (.block b))) _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    cond (noDraw_bind (noDraw_each fun k => ?_) fun _ => trivial) trivial
  beta_reduce
  generalize (List.ofFn (α := E.Block) _)[k.val / 7]? = b
  cases b
  exacts [trivial, noDraw_map _ (commit _ _ _ _ _ _)]
theorem Commits.step (h : Commits nm s.secrets.id a a') (run : s.run r = .coinOpened t string tid own L) (o) :
    eval a (Graupel.step (fill nm s) r (.coinOpeners o)) = Prod.map id (fill nm) (eval a' (Graupel.step s r (.coinOpeners o))) := by
  have run' : (fill nm s).run r = .coinOpened t string tid own L := congrArg (fillRun nm s.secrets.id) run
  have sec : (fill nm s).secrets = s.secrets := rfl
  have stop : ((.dropped, (fill nm s).put r .idle) : Graupel.Output × State E) = Prod.map id (fill nm) (.dropped, s.put r .idle) := by
    rw [Prod.map, fill_put]; rfl
  have next {α β : Type} {φ : β → β} {p : Graupel.Code E α} {f f' : α → Graupel.Code E β} (u : Only (fun c => NoName c ∧ NoCommit c) p)
      (k : ∀ v, eval a (f v) = φ (eval a' (f' v))) : eval a (p >>= f) = φ (eval a' (p >>= f')) := by
    rw [eval_bind, eval_bind, h.eval_eq u]; exact k _
  have one {c : Call E} (u : NoName c := by trivial) (v : NoCommit c := by trivial) :
    Only (fun c => NoName c ∧ NoCommit c) (call c : Graupel.Code E _) := only_call ⟨u, v⟩
  unfold Graupel.step
  simp only [run, run', sec]
  split_ifs
  swap; · exact stop
  refine next (only_openAll (fun _ _ => one) ..) ?_
  rintro (_ | pieces)
  · exact stop
  refine next one fun _ => next (only_each fun _ => Only.bind one fun _ => one) fun α => next one fun _ =>
    next (only_mapM (fun b => one (c := .hash (.block b))) _) fun _ => next one fun rid => ?_
  generalize (List.ofFn fun b => E.eval s.secrets.table (α b)) = blocks
  by_cases ok : (∀ b ∈ blocks, E.passes b) ∧ s.batch rid = none
  swap; · rw [if_neg ok, if_neg (by rwa [fill_none])]; exact stop
  rw [if_pos ok, if_pos (by rwa [fill_none]), eval_bind, eval_bind, eval_pure, eval_pure, eval_forEach, eval_forEach, Prod.map,
    fill_store, fill_put]
  refine congrArg₂ (fun x y => (Graupel.Output.commitments rid x, State.store _ rid (Batch.committed t y))) (funext fun k => ?_)
    (funext fun k => ?_) <;> beta_reduce <;> cases blocks[k.val / 7]? <;> simp only [Option.map_some, Option.map_none, h.commitW] <;> rfl
end Graupel.Turns.Crew.Hidden
