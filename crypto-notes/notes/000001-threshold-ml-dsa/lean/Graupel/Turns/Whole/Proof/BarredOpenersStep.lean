import Graupel.Turns.Crew.Proof.Openers
import Graupel.Turns.Whole.Proof.BarredNamed
/-! # Graupel with tokens: steps on states whose openers are named and not held -/
noncomputable section
namespace Graupel.Turns.Whole.Barred.Hidden
export Crew.Hidden (only_same eval_mapM noDraw_mapM named fillBatch NoCommit Commits eval_forEach calls_serve calls_only callMark
  calls_none Tied Tied.pure fixed_next fixed_via Hid Hid.late Hid.Open late_flips late_open)
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Text (map_twice then_map)
variable {E : Evaluator} {Z : Sizes} {Q α β γ : Type} {R : Q → Type} {n : ℕ}

/-! ## Openers by name -/
variable (nm : Name → Opener)
def fillRun (i : Party) : Run E → Run E
  | .opened t rid v μ x kept => .opened t rid v μ x fun a => (kept a).map (named nm i rid a)
  | y => y
/-- The state with the named openers in its batches and in the runs that have opened. -/
def fill (s : State E) : State E :=
  ⟨s.secrets, s.s1, fun r => fillRun nm s.secrets.id (s.run r), fun rid => (s.batch rid).map (fillBatch nm s.secrets.id rid)⟩
variable {nm} {s : State E} {r : ℕ}
theorem fill_put (y : Run E) : fill nm (s.put r y) = (fill nm s).put r (fillRun nm s.secrets.id y) := by
  simp only [fill, State.put]; congr 1; funext r'
  by_cases e : r' = r
  · subst e; simp
  · simp [update_of_ne e]
theorem fill_store (rid) (b : Batch E) : fill nm (s.store rid b) = (fill nm s).store rid (fillBatch nm s.secrets.id rid b) := by
  simp only [fill, State.store]; congr 1; funext r'
  by_cases e : r' = rid
  · subst e; simp
  · simp [update_of_ne e]
theorem fill_alive (rid) : (fill nm s).Alive rid ↔ s.Alive rid := by
  unfold State.Alive; dsimp only [fill]
  rcases s.batch rid with _ | _ | _ | _ <;> simp [fillBatch]
theorem fill_none (rid) : (fill nm s).batch rid = none ↔ s.batch rid = none := by simp [fill]
/-- The input starts no signing run and no approval, and it is not the step that draws openers. -/
def Plain (s : State E) (r : ℕ) : Input → Prop
  | .opening .. | .approval .. => False
  | .coinOpeners _ => ∀ t string tid own L, s.run r ≠ .coinOpened t string tid own L
  | _ => True
theorem Plain.other {x} (h : Plain s r x) : Other x := by cases x <;> trivial
theorem step_fill {x} (h : Plain s r x) (same : fillRun nm s.secrets.id (s.run r) = s.run r) :
    step Z (fill nm s) r x = Prod.map id (fill nm) <$> step Z s r x := by
  have bind {α : Type} {f : Output × State E → Output × State E} {q : Code E α}
      {g g' : α → Code E (Output × State E)} (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) :=
    (congrArg _ (funext h)).trans (then_map ..).symm
  have map {α : Type} {f : Output × State E → Output × State E} {q : Code E α}
      {g g' : α → Output × State E} (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q :=
    (congrArg (· <$> q) (funext h)).trans (map_twice ..).symm
  have cond {f : Output × State E → Output × State E} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'}
      {a b a' b' : Code E (Output × State E)} (e : c' ↔ c) (h : a' = f <$> a) (h' : b' = f <$> b) :
      ite c' a' b' = f <$> ite c a b := by
    by_cases u : c
    · rw [if_pos u, if_pos (e.2 u), h]
    · rw [if_neg u, if_neg (mt e.1 u), h']
  have done {y : Output} {a b : State E} (e : a = fill nm b) :
      (pure (y, a) : Code E _) = Prod.map id (fill nm) <$> pure (y, b) := e ▸ rfl
  have drop (rid) : ((fill nm s).put r .idle).store rid .dropped = fill nm ((s.put r .idle).store rid .dropped) := by
    rw [fill_store, fill_put]; rfl
  have run : (fill nm s).run r = s.run r := same
  have sec : (fill nm s).secrets = s.secrets := rfl
  have s1 : (fill nm s).s1 = s.s1 := rfl
  unfold step
  dsimp only
  rw [run, sec, s1]
  simp only [old_bind, old_map, old_ite, old_pure]
  split
  · exact cond .rfl (bind fun _ => bind fun _ => bind fun _ => bind fun _ => done (by rw [fill_put]; rfl)) rfl
  · exact cond .rfl (done (by rw [fill_put]; rfl)) (done (by rw [fill_put]; rfl))
  · next e => exact (h _ _ _ _ _ e).elim
  · next rid x _ =>
    rw [show (fill nm s).batch rid = (s.batch rid).map (fillBatch nm s.secrets.id rid) from rfl]
    rcases s.batch rid with _ | ⟨t, kept⟩ | _ | _
    · rfl
    · refine cond (forall_congr' fun a => and_congr_right fun _ => and_congr_right fun _ => ?_) (map fun v => ?_) (done (drop rid))
      · beta_reduce; cases kept a <;> rfl
      · rw [Prod.map, fill_store, fill_put]
        refine congrArg (fun k => (Output.done, State.store _ rid (Batch.ready t v x k))) (funext fun a => ?_)
        beta_reduce; cases kept a <;> rfl
    · rfl
    · rfl
  · exact h.elim
  · exact h.elim
  · refine cond (not_congr (fill_alive _)) rfl (cond .rfl (done (drop _)) (bind fun _ => cond .rfl (done (drop _)) (bind fun _ => map fun _ => ?_)))
    rw [Prod.map, fill_put]; rfl
  · exact cond (not_congr (fill_alive _)) rfl (cond .rfl (done (drop _)) (bind fun _ => bind fun _ => done (by rw [fill_put]; rfl)))
  · refine cond (not_congr (fill_alive _)) rfl ?_
    split
    · rfl
    · refine cond .rfl (cond .rfl (map fun _ => ?_) (done (by rw [fill_put]; rfl))) (done (drop _))
      rw [Prod.map, fill_put]; rfl
  · rfl
theorem only_step {x} (h : Plain s r x) : Only Fine (step Z s r x) :=
  fine_step Z s r x fun _ _ _ _ _ _ e u => by subst u; exact h _ _ _ _ _ e

/-! ## What a step leaves -/
/-- Attempt a of the batch rid was not opened. -/
def Free (s : State E) (rid : Digest) (a : Attempt) : Prop := match s.batch rid with
  | none | some (.committed ..) => True
  | some (.ready _ _ _ kept) => (kept a).isSome
  | some .dropped => False
/-- The step keeps the secrets, frees no attempt and opens no run. -/
structure Keeps (s s' : State E) : Prop where
  secrets : s'.secrets = s.secrets
  free : ∀ rid a, Free s' rid a → Free s rid a
  runs : ∀ r t rid v μ x kept, s'.run r = .opened t rid v μ x kept →
    ∃ kept', s.run r = .opened t rid v μ x kept' ∧ ∀ a, (kept' a).isSome = (kept a).isSome
theorem Keeps.refl : Keeps s s := ⟨rfl, fun _ _ => id, fun _ _ _ _ _ _ _ e => ⟨_, e, fun _ => rfl⟩⟩
theorem Keeps.trans {s' s'' : State E} (k : Keeps s s') (k' : Keeps s' s'') : Keeps s s'' :=
  ⟨k'.secrets.trans k.secrets, fun d a f => k.free d a (k'.free d a f), fun r _ _ _ _ _ _ e =>
    let ⟨_, e, u⟩ := k'.runs r _ _ _ _ _ _ e; let ⟨_, e, v⟩ := k.runs r _ _ _ _ _ _ e; ⟨_, e, fun a => (v a).trans (u a)⟩⟩
theorem Keeps.put {y : Run E} (h : ∀ t rid v μ x kept, y ≠ .opened t rid v μ x kept) : Keeps s (s.put r y) := by
  refine ⟨rfl, fun _ _ => id, fun r' _ _ _ _ _ _ e => ?_⟩
  by_cases u : r' = r
  · subst u; exact (h _ _ _ _ _ _ (by simpa [State.put] using e)).elim
  · exact ⟨_, (update_of_ne u ..).symm.trans e, fun _ => rfl⟩
theorem Keeps.store {s' : State E} (k : Keeps s s') {rid b} (h : ∀ a, Free (s'.store rid b) rid a → Free s rid a) :
    Keeps s (s'.store rid b) := by
  refine ⟨k.secrets, fun rid' a f => ?_, k.runs⟩
  by_cases u : rid' = rid
  · subst u; exact h a f
  · refine k.free rid' a ?_
    unfold Free at f ⊢; rwa [show (s'.store rid b).batch rid' = s'.batch rid' from update_of_ne u ..] at f
theorem Keeps.idle : Keeps s (s.put r .idle) := Keeps.put fun _ _ _ _ _ _ => nofun
theorem Keeps.drop (rid) : Keeps s ((s.put r .idle).store rid .dropped) := Keeps.idle.store fun a f => by
  unfold Free at f; rw [show (State.store _ rid .dropped).batch rid = some .dropped from update_self ..] at f; exact f.elim
theorem keeps_step {x} (h : Other x) : Leaves (fun y => Keeps s y.2) (step Z s r x) :=
  Proof.Hops.Keygen.leaves_mono (leaves_step Z s r x) fun y u => by
    cases u
    case approved => exact Keeps.refl
    case opened e _ _ => subst e; exact False.elim h
    case bound e => exact (Keeps.put (y := .bound _) fun _ _ _ _ _ _ => nofun).store fun a _ => by unfold Free; rw [e]; trivial
    case ready e => exact Keeps.idle.store fun a _ => by unfold Free; rw [e]; trivial
    all_goals first | exact Keeps.refl | exact Keeps.drop _ | exact Keeps.put fun _ _ _ _ _ _ => nofun

/-! ## The step that draws the openers -/
section
variable {a a' : (x : Call E) → x.Ans}
theorem commits_commitW {p : Secrets} (h : Commits nm p.id a a') (S string rid k) (b : E.Block) :
    eval a (commitW p S string rid k b) =
      (named nm p.id rid k (eval a' (commitW p S string rid k b)).1, (eval a' (commitW p S string rid k b)).2) := by
  have c (u : Use) (x) (ne : Crew.Hidden.NoName (E := E) (.prf p.id (.coins p.id string u x))) :
      eval a' (coins (E := E) p string u x) = eval a (coins p string u x) := h.same _ ne trivial
  have pad : eval a' (pad (E := E) p S .w ⟨rid, k, 0⟩) = eval a (pad p S .w ⟨rid, k, 0⟩) :=
    h.eval_eq (only_pad fun _ _ => ⟨trivial, trivial⟩)
  have name : eval a (coins (E := E) p string .wOpener ⟨rid, k, 0⟩) = nm (p.id, rid, k) := h.name ..
  have commit (o) : eval a' (oracle (E := E) (.wCommit rid k p.id o)) = eval a (oracle (.wCommit rid k p.id (nm (p.id, rid, k)))) :=
    h.commit ..
  unfold commitW
  simp only [eval_bind, eval_pure, c .wideNoise _ trivial, c .narrowNoise _ trivial, pad, commit]
  rw [name]
  rfl
end
variable {t string tid own L}
/-- The step, as Graupel's code. -/
def drawing (s : State E) (r : ℕ) (t : Task) (string : Seed) (tid : Digest) (own : Opener) (L : ByParty Digest) (o : ByParty Opener) :
    Graupel.Code E (Output × State E) := let p := s.secrets
  if ¬ (On (· ∈ t.signers) o ∧ o p.id = some own) then pure (.dropped, s.put r .idle) else
    openAll t.signers (fun j o => oracle (.coinCommit tid j o)) L o >>= fun
    | none => pure (.dropped, s.put r .idle)
    | some pieces => do
      let coin ← oracle (.coin tid L (t.signers.sort.map fun j => (pieces j).getD 0))
      let α ← each (t.extra + 1) fun b => oracle (.blockId coin (b.castLE t.extra.2)) >>= fun id => oracle (.streams id)
      let blocks := List.ofFn fun b => E.eval p.table (α b)
      let rid ← hash (.blocks (← hash (.batch tid L coin)) (← blocks.mapM fun b => hash (.block b)))
      if (∀ b ∈ blocks, E.passes b) ∧ s.batch rid = none then do
        let y ← forEach (fun a => blocks[a.val / 7]?) (commitW p t.signers string rid)
        pure (.commitments rid fun a => (y a).map (·.2),
          (s.put r (.bound rid)).store rid (.committed t fun a => (y a).map fun v => (v.1, v.2.1)))
      else pure (.dropped, s.put r .idle)
theorem step_drawing (run : s.run r = .coinOpened t string tid own L) (o) :
    step Z s r (.coinOpeners o) = old (drawing s r t string tid own L o) := by
  unfold step drawing
  simp only [run]
  split_ifs
  swap; · rfl
  rw [old_bind]
  exact congrArg _ (funext fun | none => rfl | some _ => rfl)
theorem noDraw_drawing (o) : NoDraw (drawing s r t string tid own L o) := by
  have coin (p s u x) : NoDraw (coins (E := E) p s u x) := noDraw_call _
  have cond {α : Type} {c : Prop} {_ : Decidable c} {p q : Graupel.Code E α} (h : NoDraw p) (h' : NoDraw q) : NoDraw (ite c p q) := by
    split_ifs <;> assumption
  have commit (p S string rid k) (b : E.Block) : NoDraw (commitW p S string rid k b) :=
    noDraw_bind (coin _ _ _ _) fun _ => noDraw_bind (coin _ _ _ _) fun _ => noDraw_bind (noDraw_map _ (noDraw_each fun _ => cond (noDraw_call _) trivial))
      fun _ => noDraw_bind (coin _ _ _ _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial
  unfold drawing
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
theorem commits_drawing {a a' : (x : Call E) → x.Ans} (h : Commits nm s.secrets.id a a') (o) :
    eval a (drawing (fill nm s) r t string tid own L o) = Prod.map id (fill nm) (eval a' (drawing s r t string tid own L o)) := by
  have sec : (fill nm s).secrets = s.secrets := rfl
  have stop : ((.dropped, (fill nm s).put r .idle) : Output × State E) = Prod.map id (fill nm) (.dropped, s.put r .idle) := by
    rw [Prod.map, fill_put]; rfl
  have next {α β : Type} {φ : β → β} {p : Graupel.Code E α} {f f' : α → Graupel.Code E β}
      (u : Only (fun c => Crew.Hidden.NoName c ∧ NoCommit c) p)
      (k : ∀ v, eval a (f v) = φ (eval a' (f' v))) : eval a (p >>= f) = φ (eval a' (p >>= f')) := by
    rw [eval_bind, eval_bind, h.eval_eq u]; exact k _
  have one {c : Call E} (u : Crew.Hidden.NoName c := by trivial) (v : NoCommit c := by trivial) :
    Only (fun c => Crew.Hidden.NoName c ∧ NoCommit c) (call c : Graupel.Code E _) := only_call ⟨u, v⟩
  unfold drawing
  simp only [sec]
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
  refine congrArg₂ (fun x y => (Output.commitments rid x, State.store _ rid (Batch.committed t y))) (funext fun k => ?_)
    (funext fun k => ?_) <;> beta_reduce <;> cases blocks[k.val / 7]? <;>
    simp only [Option.map_some, Option.map_none, commits_commitW h] <;> rfl
end Graupel.Turns.Whole.Barred.Hidden
