import Common.Hops.Proof.Eval
import Graupel.Turns.Crew.Proof.Hosting
/-! # Graupel by turns: Graupel's steps on states whose openers are named and not held -/
noncomputable section
namespace Graupel.Turns.Crew.Hidden
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Text (map_twice then_map)
variable {E : Evaluator} {Q α β γ : Type} {R : Q → Type} {n : ℕ}

theorem only_same {P : Q → Prop} {p : Prog Q R α} (h : Only P p) {g g' : (x : Q) → R x} (e : ∀ x, P x → g x = g' x) :
    fixed g p = fixed g' p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b (h b))
  | ask x k ih => show fixed g (k (g x)) = fixed g' (k (g' x)); rw [← e x h.1]; exact ih _ (h.2 _)
theorem eval_mapM (g : (x : Q) → R x) (f : β → Prog Q R α) (l : List β) : eval g (l.mapM f) = l.map fun b => eval g (f b) := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.mapM_cons]; simp only [eval_bind, eval_pure, ih, List.map_cons]
theorem noDraw_mapM {f : β → Prog Q R α} (h : ∀ b, NoDraw (f b)) (l : List β) : NoDraw (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons b l ih => rw [List.mapM_cons]; exact noDraw_bind (h b) fun _ => noDraw_bind ih fun _ => trivial

/-! ## Openers by name -/
variable (nm : Name → Opener)
def named (i : Party) (rid : Digest) (a : Attempt) (k : Kept E) : Kept E := { k with opener := nm (i, rid, a) }
def fillRun (i : Party) : Run E → Run E
  | .opened t rid v μ x kept => .opened t rid v μ x fun a => (kept a).map (named nm i rid a)
  | y => y
def fillBatch (i : Party) (rid : Digest) : Batch E → Batch E
  | .committed t kept => .committed t fun a => (kept a).map fun k => (named nm i rid a k.1, k.2)
  | .ready t v x kept => .ready t v x fun a => (kept a).map (named nm i rid a)
  | .dropped => .dropped
/-- The state with the named openers in its batches and in the runs that have opened. -/
def fill (s : State E) : State E :=
  ⟨s.secrets, fun r => fillRun nm s.secrets.id (s.run r), fun rid => (s.batch rid).map (fillBatch nm s.secrets.id rid)⟩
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
/-- The input starts no signing run, and it is not the step that draws openers. -/
def Plain (s : State E) (r : ℕ) : Graupel.Input → Prop
  | .sign .. => False
  | .coinOpeners _ => ∀ t string tid own L, s.run r ≠ .coinOpened t string tid own L
  | _ => True
theorem step_fill {x} (h : Plain s r x) (same : fillRun nm s.secrets.id (s.run r) = s.run r) :
    Graupel.step (fill nm s) r x = Prod.map id (fill nm) <$> Graupel.step s r x := by
  have bind {α : Type} {f : Graupel.Output × State E → Graupel.Output × State E} {q : Graupel.Code E α}
      {g g' : α → Graupel.Code E (Graupel.Output × State E)} (h : ∀ a, g' a = f <$> g a) : q >>= g' = f <$> (q >>= g) :=
    (congrArg _ (funext h)).trans (then_map ..).symm
  have map {α : Type} {f : Graupel.Output × State E → Graupel.Output × State E} {q : Graupel.Code E α}
      {g g' : α → Graupel.Output × State E} (h : ∀ a, g' a = f (g a)) : g' <$> q = f <$> g <$> q :=
    (congrArg (· <$> q) (funext h)).trans (map_twice ..).symm
  have cond {f : Graupel.Output × State E → Graupel.Output × State E} {c c' : Prop} {_ : Decidable c} {_ : Decidable c'}
      {a b a' b' : Graupel.Code E (Graupel.Output × State E)} (e : c' ↔ c) (h : a' = f <$> a) (h' : b' = f <$> b) :
      ite c' a' b' = f <$> ite c a b := by
    by_cases u : c
    · rw [if_pos u, if_pos (e.2 u), h]
    · rw [if_neg u, if_neg (mt e.1 u), h']
  have done {y : Graupel.Output} {a b : State E} (e : a = fill nm b) :
      (pure (y, a) : Graupel.Code E _) = Prod.map id (fill nm) <$> pure (y, b) := e ▸ rfl
  have drop (rid) : ((fill nm s).put r .idle).store rid .dropped = fill nm ((s.put r .idle).store rid .dropped) := by
    rw [fill_store, fill_put]; rfl
  have run : (fill nm s).run r = s.run r := same
  have sec : (fill nm s).secrets = s.secrets := rfl
  unfold Graupel.step
  dsimp only
  rw [run, sec]
  split
  · exact cond .rfl (bind fun _ => bind fun _ => bind fun _ => bind fun _ => done (by rw [fill_put]; rfl)) rfl
  · exact cond .rfl (done (by rw [fill_put]; rfl)) (done (by rw [fill_put]; rfl))
  · next e => exact (h _ _ _ _ _ e).elim
  · next rid x _ =>
    rw [show (fill nm s).batch rid = (s.batch rid).map (fillBatch nm s.secrets.id rid) from rfl]
    rcases s.batch rid with _ | ⟨t, kept⟩ | _ | _
    · rfl
    · refine cond (forall_congr' fun a => and_congr_right fun _ => ?_) (map fun v => ?_) (done (drop rid))
      · beta_reduce; cases kept a <;> rfl
      · rw [Prod.map, fill_store, fill_put]
        refine congrArg (fun k => (Graupel.Output.done, State.store _ rid (Batch.ready t v x k))) (funext fun a => ?_)
        beta_reduce; cases kept a <;> rfl
    · rfl
    · rfl
  · exact h.elim
  · refine cond (not_congr (fill_alive _)) rfl (cond .rfl (done (drop _)) (bind fun _ => cond .rfl (done (drop _)) (bind fun _ => map fun _ => ?_)))
    rw [Prod.map, fill_put]; rfl
  · refine cond (not_congr (fill_alive _)) rfl (cond .rfl (done (drop _)) (bind fun _ => map fun _ => ?_))
    rw [Prod.map, fill_put]; rfl
  · rfl

/-! ## Calls -/
/-- The call reads no opener of an attempt. -/
def NoName : Call E → Prop | .prf _ (.coins _ _ .wOpener _) => False | _ => True
theorem noName_pad (p S m x) : Only NoName (pad (E := E) p S m x) := only_pad fun _ _ => trivial
theorem only_value (p S view a k) : Only NoName (shareValue (E := E) p S view a k) :=
  (only_call trivial).bind fun _ => (only_call trivial).bind fun _ => (noName_pad ..).map
theorem only_response (p S rid view a k) : Only NoName (shareResponse (E := E) p S rid view a k) := by
  unfold shareResponse
  repeat first
    | exact trivial
    | refine Only.bind (by first | exact only_call trivial | exact noName_pad .. | exact only_each fun _ => only_call trivial) fun _ => ?_
theorem only_step {x} (h : Plain s r x) : Only NoName (Graupel.step s r x) := by
  have cond {α : Type} {c : Prop} {_ : Decidable c} {a b : Graupel.Code E α} (h : Only NoName a) (h' : Only NoName b) :
    Only NoName (ite c a b) := by split_ifs <;> assumption
  unfold Graupel.step
  dsimp only
  split
  · exact cond (fun _ => (only_call trivial).bind fun _ => (only_call trivial).bind fun _ => (only_call trivial).bind fun _ => trivial) trivial
  · exact cond trivial trivial
  · next e => exact (h _ _ _ _ _ e).elim
  · split
    exacts [cond (only_call trivial).map trivial, trivial]
  · exact h.elim
  · refine cond trivial (cond trivial (Only.bind (only_forEach fun _ _ _ => Only.bind (only_openAll (fun _ _ => only_call trivial) ..) ?_)
      fun _ => cond trivial ((only_call trivial).bind fun _ => (only_forEach fun _ _ _ => only_value ..).map)))
    rintro (_ | _)
    exacts [trivial, (only_pick (fun _ => trivial) ..).map]
  · exact cond trivial (cond trivial ((only_call trivial).bind fun _ => (only_forEach fun _ _ _ => only_response ..).map))
  · trivial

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
theorem keeps_step {x} (h : ∀ S rid I m, x ≠ .sign S rid I m) : Leaves (fun y => Keeps s y.2) (Graupel.step s r x) := by
  have cond {c : Prop} {_ : Decidable c} {a b : Graupel.Code E (Graupel.Output × State E)} (h : c → Leaves (fun y => Keeps s y.2) a)
    (h' : Leaves (fun y => Keeps s y.2) b) : Leaves (fun y => Keeps s y.2) (ite c a b) := by
    split_ifs with u; exacts [h u, h']
  have skip {α : Type} {q : Graupel.Code E α} {f : α → Graupel.Code E (Graupel.Output × State E)}
    (h : ∀ a, Leaves (fun y => Keeps s y.2) (f a)) : Leaves (fun y => Keeps s y.2) (q >>= f) :=
    leaves_bind (leaves_true q) fun a _ => h a
  unfold Graupel.step
  dsimp only
  split
  · exact cond (fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun _ => Keeps.put fun _ _ _ _ _ _ => nofun) Keeps.refl
  · exact cond (fun _ => Keeps.put fun _ _ _ _ _ _ => nofun) (Keeps.put fun _ _ _ _ _ _ => nofun)
  · refine cond (fun _ => Keeps.idle) (skip ?_)
    rintro (_ | _)
    · exact Keeps.idle
    · refine skip fun _ => skip fun _ => skip fun _ => skip fun _ => skip fun rid => cond (fun u => skip fun _ => ?_) Keeps.idle
      exact (Keeps.put (y := .bound rid) fun _ _ _ _ _ _ => nofun).store fun a _ => by unfold Free; rw [u.2]; trivial
  · split
    · next e => exact cond (fun _ => leaves_map _ fun _ => Keeps.idle.store fun a _ => by unfold Free; rw [e]; trivial) (Keeps.drop _)
    · exact Keeps.refl
  · exact (h _ _ _ _ rfl).elim
  · exact cond (fun _ => Keeps.refl) (cond (fun _ => Keeps.drop _) (skip fun _ => cond (fun _ => Keeps.drop _)
      (skip fun _ => leaves_map _ fun _ => Keeps.put fun _ _ _ _ _ _ => nofun)))
  · exact cond (fun _ => Keeps.refl) (cond (fun _ => Keeps.drop _) (skip fun _ => leaves_map _ fun _ => Keeps.put fun _ _ _ _ _ _ => nofun))
  · exact Keeps.refl
end Graupel.Turns.Crew.Hidden
