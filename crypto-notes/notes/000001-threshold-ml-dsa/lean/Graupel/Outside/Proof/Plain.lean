import Graupel.Outside.Proof.Good
import Common.Tools.Coupled
import Common.OracleGames.Proof.WholeTop
/-! The steps that a light signer takes as Graupel's party does -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Threshold Form
open Function (update update_self update_of_ne)
open Common.Hop (eval eval_pure eval_bind eval_map eval_call eval_each eval_via fixed_eval)

section Sure
variable {Z α β : Type} {V : Z → Type} {g : (z : Z) → V z} {P : β → Prop}
theorem fixed_seq (g : (z : Z) → V z) (p : Prog Z V α) (f : α → Prog Z V β) :
    fixed g (p >>= f) = (fixed g p).bind fun a => fixed g (f a) := fixed_bind' g p f
theorem fixed_image (g : (z : Z) → V z) (f : α → β) (p : Prog Z V α) : fixed g (f <$> p) = (fixed g p).map f := fixed_bind' g p _
/-- Each result on the oracles g meets P. -/
def Sure (g : (z : Z) → V z) (p : Prog Z V β) (P : β → Prop) : Prop := ∀ z ∈ (fixed g p).support, P z
theorem sure_pure {b : β} (h : P b) : Sure g (pure b) P := fun _ e => (PMF.mem_support_pure_iff _ _).1 e ▸ h
theorem sure_skip {p : Prog Z V α} {f : α → Prog Z V β} (h : ∀ a, Sure g (f a) P) : Sure g (p >>= f) P := fun z e => by
  rw [fixed_seq, PMF.mem_support_bind_iff] at e; obtain ⟨a, -, e⟩ := e; exact h a z e
theorem sure_quiet {p : Prog Z V α} {f : α → Prog Z V β} (q : NoDraw p) (h : Sure g (f (eval g p)) P) : Sure g (p >>= f) P := by
  unfold Sure; rwa [fixed_seq, fixed_eval g q, PMF.pure_bind]
theorem sure_map {p : Prog Z V α} {f : α → β} (h : ∀ a, P (f a)) : Sure g (f <$> p) P := sure_skip fun a => sure_pure (h a)
theorem sure_ite {c : Prop} [Decidable c] {p p' : Prog Z V β} (h : c → Sure g p P) (h' : ¬ c → Sure g p' P) :
    Sure g (if c then p else p') P := by split_ifs with e; exacts [h e, h' e]
theorem fixed_via_quiet {Z' : Type} {V' : Z' → Type} (g : (z : Z) → V z) {r : (z : Z') → Prog Z V (V' z)} (q : ∀ z, NoDraw (r z))
    (p : Prog Z' V' α) : fixed g (p.via r) = fixed (fun z => eval g (r z)) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact (fixed_bind' g _ _).trans (by rw [fixed_eval g (q z), PMF.pure_bind]; exact ih _)
end Sure

variable {Λ : Form} {g : (z : Oracle) → z.Ans} {x : Λ.W.Entries} {p : Secrets} {u : Λ.State} {v : Seen} {r : ℕ}
  {keys : Party → Key} {test : Λ.Test → Prop}
theorem map_ite' {Z α β : Type} {V : Z → Type} (f : α → β) (c : Prop) [Decidable c] (a b : Prog Z V α) :
    f <$> (if c then a else b) = if c then f <$> a else f <$> b := by split_ifs <;> rfl
theorem liveOf_map {β γ : Type} (f : Attempt → β → γ) (kept : ByAttempt β) (c) :
    liveOf (fun a => (kept a).map (f a)) c = fun a => (liveOf kept c a).map fun k => (f a k.1, k.2) := by
  funext a; unfold liveOf; dsimp only; cases kept a <;> cases (c a).join.join <;> rfl
theorem nowOf_map {β γ : Type} (f : Attempt → β → γ) (live : ByAttempt β) (c) :
    nowOf (fun a => (live a).map (f a)) c = fun a => (nowOf live c a).map fun k => (f a k.1, k.2) := by
  funext a; unfold nowOf; dsimp only; cases live a <;> cases c a <;> rfl
theorem mem_liveOf {β : Type} {kept : ByAttempt β} {c a k} (h : k ∈ liveOf kept c a) : k.1 ∈ kept a ∧ k.2 ∈ (c a).join.join := by
  unfold liveOf at h; revert h; cases kept a <;> cases (c a).join.join <;> simp; rintro rfl; exact ⟨rfl, rfl⟩
theorem mem_nowOf {β : Type} {live : ByAttempt β} {c a k} (h : k ∈ nowOf live c a) : k.1 ∈ live a ∧ k.2 ∈ c a := by
  unfold nowOf at h; revert h; cases live a <;> cases c a <;> simp; rintro rfl; exact ⟨rfl, rfl⟩
theorem forEach_map {E : Evaluator} {β β' γ : Type} {n : ℕ} (L : Fin n → Option β) (m : Fin n → β → β')
    {f : Fin n → β' → Graupel.Code E γ} {f' : Fin n → β → Graupel.Code E γ} (h : ∀ a, ∀ k ∈ L a, f a (m a k) = f' a k) :
    forEach (fun a => (L a).map (m a)) f = forEach L f' := by
  unfold forEach; congr 1; funext a; dsimp only
  rcases e : L a with _ | k
  · rfl
  · exact congrArg (some <$> ·) (h a k e)
theorem picks_map {β γ : Type} (f : Attempt → β → γ) (kept : ByAttempt β) (A S rid μ b o) :
    picks (Λ := Λ) A S rid μ b (fun a => (kept a).map (f a)) o = picks A S rid μ b kept o := forEach_map _ _ fun _ _ _ => rfl
theorem opened_map (f : Attempt → Λ.Block) (t) (kept : ByAttempt (Kept Λ.E)) (o) :
    Opened p t (fun a => (kept a).map (keptWith (f a))) o ↔ Opened p t kept o := by
  unfold Opened; simp only [Option.isSome_map]; refine forall_congr' fun a => and_congr_right fun _ => ?_
  cases kept a <;> simp [keptWith]

theorem step_mend (h : Good g x p u v) {y : Input} (d : ¬ Departs Λ (u.base.run r) y) :
    Graupel.step (mend (trueAt g p u) u.base) r y = (fun z => (z.1, mend (trueAt g p u) z.2)) <$> Graupel.step u.base r y := by
  have run := h.runs r
  have m := mend_run (trueAt g p u) u.base r
  by_cases fit : Fits (u.base.run r) y
  swap
  · rw [at_other fit, at_other]; · rfl
    rw [m]; revert fit; cases u.base.run r <;> cases y <;> exact id
  rcases e : u.base.run r with _ | _ | _ | ⟨rid⟩ | ⟨t, rid, view, μ, b, kept⟩ | ⟨t, rid, view, live⟩ <;> rw [e] at fit d run m <;>
    cases y <;> try exact fit.elim
  · rw [at_start e, at_start m, map_ite']
    simp only [_root_.map_bind, map_pure, mend_put, mendRun, mend_secrets]
    rfl
  · rename_i S rid I msg
    have mb := mend_batch (trueAt g p u) u.base rid
    rcases e' : u.base.batch rid with _ | _ | ⟨t, view, b, kept⟩ | _ <;> rw [e'] at mb
    iterate 2 rw [at_sign' e (by simp [e']), at_sign' m (by simp [mb, mendBatch])]; rfl
    swap; · rw [at_sign' e (by simp [e']), at_sign' m (by simp [mb, mendBatch])]; rfl
    rw [at_sign e e', at_sign m mb, map_ite']
    simp only [_root_.map_bind, map_pure, mend_put, mend_store, mendRun, mendBatch, mend_secrets, Option.isSome_map]
    have e1 (a) : (if a ∈ I then (kept a).map (keptWith (trueAt g p u rid a)) else none) =
        (if a ∈ I then kept a else none).map (keptWith (trueAt g p u rid a)) := by split_ifs <;> rfl
    have e2 (a) : (if a ∈ I then none else (kept a).map (keptWith (trueAt g p u rid a))) =
        (if a ∈ I then none else kept a).map (keptWith (trueAt g p u rid a)) := by split_ifs <;> rfl
    simp only [e1, e2, Option.map_map]
    rfl
  · rw [at_list e, at_list m, map_pure, mend_secrets]
    split_ifs <;> simp only [mend_put, mendRun]
  · exact (d trivial).elim
  · rename_i b
    have mb := mend_batch (trueAt g p u) u.base rid
    rcases e' : u.base.batch rid with _ | ⟨t, kept⟩ | _ | _ <;> rw [e'] at mb
    rotate_left 2
    iterate 3 rw [at_bodies' e (by simp [e']), at_bodies' m (by simp [mb, mendBatch])]; rfl
    rw [at_bodies e e', at_bodies m mb, map_ite', mend_secrets]
    have e1 : Summed u.base.secrets t (fun a => (kept a).map fun k => (keptWith (trueAt g p u rid a) k.1, k.2)) b ↔
        Summed u.base.secrets t kept b := by
      unfold Summed; refine forall_congr' fun a => ?_; dsimp only; cases kept a <;> simp
    simp only [e1, Functor.map_map, map_pure, mend_put, mend_store, mendRun, mendBatch, Option.map_map]
    rfl
  · have ah : Λ.lists.ahead := not_not.1 d
    rw [at_open e, at_open m, map_ite', map_ite']
    simp only [mend_alive, mend_secrets, opened_map, picks_map, _root_.map_bind, map_ite', map_pure, Functor.map_map, mend_put,
      mend_store, mendRun, mendBatch, liveOf_map]
    congr 3; funext c; congr 2; funext view'; congr 1
    refine forEach_map _ _ fun a k hk => ?_
    rw [value_eq, value_eq, run.2.2.1 a _ (mem_liveOf hk).1 ah, h.secrets]; rfl
  · have ah : Λ.lists.ahead := not_not.1 d
    rw [at_tell e, at_tell m, map_ite', map_ite']
    simp only [mend_alive, mend_secrets, Option.isSome_map, _root_.map_bind, map_pure, Functor.map_map, mend_put,
      mend_store, mendRun, mendBatch, nowOf_map]
    congr 3; funext view'; congr 1
    refine forEach_map _ _ fun a k hk => ?_
    rw [response_eq, response_eq, run.2.1 a _ (mem_nowOf hk).1 ah, h.secrets]; rfl

theorem step_good (h : Good g x p u v) {y : Input} (d : ¬ Departs Λ (u.base.run r) y) (live) :
    Sure (φ g x keys) (Graupel.step u.base r y) fun z => Good g x p { u with base := z.2 } (afterOn v r live y z.1) := by
  have run := h.runs r
  have same : Good g x p { u with base := u.base } (afterOn v r live y .refused) := by rw [afterOn_refused]; exact h
  have drop (rid) : Good g x p { u with base := (u.base.put r .idle).store rid .dropped } (afterOn v r live y .dropped) := by
    rw [afterOn_dropped]; exact h.drop
  have off {f : Seen} (e : ∀ r' ≠ r, f.task r' = v.task r' ∧ f.list r' = v.list r' ∧ f.bound r' = v.bound r' ∧
    f.request r' = v.request r' ∧ f.live r' = v.live r') : Off r v f := e
  by_cases fit : Fits (u.base.run r) y
  swap
  · rw [at_other fit]; exact sure_pure same
  rcases e : u.base.run r with _ | _ | _ | ⟨rid⟩ | ⟨t, rid, view, μ, b, kept⟩ | ⟨t, rid, view, live'⟩ <;> rw [e] at fit d run <;>
    cases y <;> try exact fit.elim
  · rw [at_start e]
    refine sure_ite (fun _ => sure_skip fun _ => sure_quiet (quiet_hash _) (sure_skip fun _ => sure_skip fun _ => sure_pure ?_))
      fun _ => sure_pure same
    exact h.put (off fun _ n => ⟨update_of_ne n .., rfl, rfl, rfl, rfl⟩) rfl (fun _ _ => rfl)
      ⟨by rw [h.secrets]; rfl, update_self ..⟩
  · rename_i S rid I msg
    by_cases e' : ∃ t view b kept, u.base.batch rid = some (.ready t view b kept)
    swap
    · rw [at_sign' e (by simpa using e')]; exact sure_pure same
    obtain ⟨t, view, b, kept, e'⟩ := e'
    have old := h.batches rid _ e'
    rw [at_sign e e']
    refine sure_ite (fun c => sure_quiet (quiet_digest _ _) (sure_skip fun view' => sure_skip fun z => sure_pure ?_))
      fun _ => sure_pure same
    refine h.next (r := r) rfl rfl h.source (off fun _ n => ⟨rfl, rfl, rfl, update_of_ne n .., rfl⟩)
      (fun r' n => ⟨update_of_ne n .., rfl⟩) (fun rid' n => ⟨?_, rfl⟩) (fun rid' n => ⟨?_, rfl⟩) ?_ fun rid' b' n => ?_
    · by_cases c : rid' = rid
      · subst c; simp [State.store]
      · simpa only [State.store, State.put, update_of_ne c] using n
    · by_cases c : rid' = rid
      · subst c; exact .inl ⟨_, _, _, _, update_self ..⟩
      · simpa only [Past, State.store, State.put, update_of_ne c] using n
    · simp only [State.put, State.store, update_self]
      refine ⟨.inl ⟨_, _, _, _, update_self ..⟩, old.1, fun a k hk => ?_, I, msg, ?_, by rw [h.secrets]; rfl, fun a => ?_⟩
      · dsimp only at hk; split_ifs at hk; exacts [old.2 a k hk, nomatch hk]
      · rw [← c.1]; exact update_self ..
      · dsimp only; split_ifs with m; exacts [iff_of_true (c.2.2 a m) m, iff_of_false nofun m]
    · by_cases c : rid' = rid
      · subst c; simp only [State.store, update_self, Option.mem_def, Option.some.injEq] at n; subst n
        refine .inr ⟨old.1, fun a k hk => ?_⟩
        dsimp only at hk; split_ifs at hk; exacts [(nomatch hk), old.2 a k hk]
      · exact .inl (by simpa only [State.store, State.put, update_of_ne c, Option.mem_def] using n)
  · rw [at_list e]
    refine sure_pure ?_
    split_ifs
    · exact h.put (off fun _ n => ⟨rfl, update_of_ne n .., rfl, rfl, rfl⟩) rfl (fun _ _ => rfl) ⟨run.1, run.2, update_self ..⟩
    · exact h.stop _
  · exact (d trivial).elim
  · rename_i b
    by_cases e' : ∃ t kept, u.base.batch rid = some (.committed t kept)
    swap
    · rw [at_bodies' e (by simpa using e')]; exact sure_pure same
    obtain ⟨t, kept, e'⟩ := e'
    have old := h.batches rid _ e'
    rw [at_bodies e e']
    refine sure_ite (fun _ => sure_map fun view => ?_) fun _ => sure_pure (drop _)
    refine h.next (r := r) rfl rfl h.source (off fun _ n => ⟨rfl, rfl, rfl, rfl, rfl⟩)
      (fun r' n => ⟨update_of_ne n .., rfl⟩) (fun rid' n => ⟨?_, rfl⟩) (fun rid' n => ?_) ?_ fun rid' b' n => ?_
    · by_cases c : rid' = rid
      · subst c; simp [State.store]
      · simpa only [State.store, State.put, update_of_ne c] using n
    · have c : rid' ≠ rid := by rintro rfl; rcases n with ⟨_, _, _, _, n⟩ | n <;> simp [e'] at n
      exact ⟨by simpa only [Past, State.store, State.put, update_of_ne c] using n, update_of_ne (run.1 ▸ c) ..⟩
    · simp only [State.put, State.store, update_self]; trivial
    · by_cases c : rid' = rid
      · subst c; simp only [State.store, update_self, Option.mem_def, Option.some.injEq] at n; subst n
        refine .inr ⟨by simp only [afterOn, run.1, update_self], fun a k hk => ?_⟩
        obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 hk
        exact old a k' hk'
      · exact .inl (by simpa only [State.store, State.put, update_of_ne c, Option.mem_def] using n)
  · rw [at_open e]
    refine sure_ite (fun _ => sure_pure same) fun _ => sure_ite (fun _ => sure_pure (drop _)) fun _ => sure_skip fun c =>
      sure_ite (fun _ => sure_pure (drop _)) fun _ => sure_skip fun view' => sure_map fun z => ?_
    exact h.put (off fun _ n => ⟨rfl, rfl, rfl, rfl, update_of_ne n ..⟩) rfl (fun _ _ => rfl)
      ⟨run.1, fun a k hk => run.2.2.1 a _ (mem_liveOf hk).1, fun n => (d n).elim⟩
  · rw [at_tell e]
    exact sure_ite (fun _ => sure_pure same) fun _ => sure_ite (fun _ => sure_pure (drop _)) fun _ => sure_skip fun _ =>
      sure_map fun z => h.stop _

/-- The replies are equal, the base holds the same state with true blocks, and B's notes are right. -/
def Tied (g : (z : Oracle) → z.Ans) (x : Λ.W.Entries) (p : Secrets) (v : Seen) (r : ℕ) (live : ByAttempt Pick) (y : Input)
    (a : Output × Λ.State) (b : Output × Graupel.State Λ.E) : Prop :=
  a.1 = b.1 ∧ b.2 = mend (trueAt g p a.2) a.2.base ∧ Good g x p a.2 (afterOn v r live y b.1)
theorem fixed_up {α : Type} (c : Graupel.Code Λ.E α) : fixed (ψ g x keys test) (up c) = fixed (φ g x keys) c :=
  fixed_via_quiet (ψ g x keys test) (r := fun c => call (Sum.inl c)) (fun _ => Hop.noDraw_call _) c
theorem plain_tied (h : Good g x p u v) {y : Input} (d : ¬ Departs Λ (u.base.run r) y) (live) :
    Coupled (Tied g x p v r live y) 1 0 (fixed (ψ g x keys test) (asBase u r y))
      (fixed (φ g x keys) (Graupel.step (mend (trueAt g p u) u.base) r y)) := by
  rw [step_mend h d, asBase, fixed_image, fixed_image, fixed_up]
  refine .of_joint ((fixed (φ g x keys) (Graupel.step u.base r y)).map fun z => (_, _)) (PMF.map_comp ..) (PMF.map_comp ..) ?_
  rintro _ hc
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
  exact ⟨rfl, rfl, step_good h d live z hz⟩
end Graupel.Outside
