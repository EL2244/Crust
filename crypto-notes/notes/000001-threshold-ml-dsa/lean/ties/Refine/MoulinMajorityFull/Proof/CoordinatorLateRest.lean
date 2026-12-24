import Refine.MoulinMajorityFull.Proof.CoordinatorPlan
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : MoulinMajority.Setup} {α β γ S : Type} {X : Tables}

theorem asked_bind (p : Prog Query Query.Ans α) (f : α → Prog Query Query.Ans β) : ∀ l a l', Bare l → l.stopped = false →
    exec X p l = (.ok a, l') → asked X (p.bind f) l = asked X (f a) l' ++ asked X p l := by
  induction p with
  | ret a => rintro l _ _ _ _ ⟨⟩; simp [Prog.bind, asked]
  | draw p k ih => exact fun l => ih _ l
  | ask q k ih =>
    rintro ⟨past, host, made, out, left, stopped⟩ a l' ⟨rfl, hp⟩ rfl e
    have host (is make) (hi : ∀ r, is (.got r) = false) : Line.onHost ⟨past, none, made, out, left, false⟩ is make =
        (none, ⟨past, none, made, out, left, true⟩) := by
      rcases past with _ | ⟨a, rest⟩
      · rfl
      · obtain ⟨r, rfl⟩ := hp a (by simp); simp [Line.onHost, hi]
    cases q with
    | fn g => exact (congrArg (· ++ _) (ih _ _ _ _ ⟨rfl, hp⟩ rfl e)).trans (List.append_assoc ..)
    | ora z => exact (congrArg (· ++ _) (ih _ _ _ _ ⟨rfl, hp⟩ rfl e)).trans (List.append_assoc ..)
    | leave m => exact ih _ _ _ _ ⟨rfl, hp⟩ rfl e
    | spent => cases e
    | trade m =>
      rcases past with _ | ⟨a, rest⟩
      · cases e
      · obtain ⟨r, rfl⟩ := hp a (by simp)
        exact ih r ⟨rest, none, made, out, none, false⟩ _ _ ⟨rfl, fun a h => hp a (by simp [h])⟩ rfl e
    | fresh pu => simp only [exec, Line.fresh] at e; rw [host _ _ fun _ => rfl] at e; cases e
    | lacks a => simp only [exec, Line.lacks] at e; rw [host _ _ fun _ => rfl] at e; cases e
    | create a x => simp only [exec, Line.create] at e; rw [host _ _ fun _ => rfl] at e; cases e
    | filled b => simp only [exec, Line.filled] at e; rw [host _ _ fun _ => rfl] at e; cases e
    | dec c => simp only [exec, Line.dec] at e; rw [host _ _ fun _ => rfl] at e; cases e
theorem bare_taped (σ : List Got) : Bare (taped σ) := ⟨rfl, by simp [Line.start]⟩
theorem Computes.exec_bind {p : Prg α} {a} (h : Computes X p a) (f : α → Prg β) (l) : exec X (p >>= f).run l = exec X (f a).run l :=
  (MoulinMajorityFull.exec_bind X p.run _ l).trans (by rw [h l]; rfl)
theorem Computes.asked_bind {p : Prg α} {a} (h : Computes X p a) (f : α → Prg β) (σ) :
    asked X (p >>= f).run (taped σ) = asked X (f a).run (taped σ) ++ asked X p.run (taped σ) :=
  Coordinator.asked_bind p.run _ _ _ _ (bare_taped σ) rfl (h _)
theorem Computes.unique {p : Prg α} {a b} (h : Computes X p a) (h' : Computes X p b) : a = b := by
  have := (h (taped [])).symm.trans (h' _)
  simp only [Prod.mk.injEq, Exit.ok.injEq, Except.ok.injEq, and_true] at this
  exact this

variable {p q ρ ρ' : Prg α} {τ τ' : List Got}
theorem rest_refl (p : Prg α) : Rest X p [] p := fun _ => ⟨rfl, List.Subset.refl _⟩
theorem Rest.trans (h : Rest X p τ ρ) (u : Rest X ρ τ' ρ') : Rest X p (τ ++ τ') ρ' := fun σ => by
  rw [List.append_assoc]; exact ⟨(h _).1.trans (u σ).1, List.Subset.trans (u σ).2 (h _).2⟩
theorem Rest.then (h : Rest X p τ ρ) (u : Rest X ρ [] ρ') : Rest X p τ ρ' := by simpa using h.trans u
theorem Rest.of_eq (h : Rest X p τ ρ) (e : ρ = ρ') : Rest X p τ ρ' := e ▸ h
theorem rest_trade (m) (κ : Got → Prg α) (g : Got) : Rest X (query (.trade m) >>= κ) [g] (κ g) := fun _ => ⟨rfl, List.Subset.refl _⟩
theorem Rest.trade {m} {κ : Got → Prg α} (h : Rest X p τ (query (.trade m) >>= κ)) (g : Got) : Rest X p (τ ++ [g]) (κ g) :=
  h.trans (rest_trade m κ g)
theorem Computes.rest {q : Prg β} {b} (h : Computes X q b) (f : β → Prg α) : Rest X (q >>= f) [] (f b) := fun σ =>
  ⟨h.exec_bind f _, by rw [List.nil_append, h.asked_bind]; exact List.subset_append_left _ _⟩
theorem Rest.computes {q : Prg β} {f : β → Prg α} {b} (h : Rest X p τ (q >>= f)) (u : Computes X q b) : Rest X p τ (f b) :=
  h.then (u.rest f)
theorem Rest.asked {q : Prg β} {f : β → Prg α} {b} (h : Rest X p τ (q >>= f)) (u : Computes X q b) :
    Coordinator.asked X q.run (taped []) ⊆ Coordinator.asked X p.run (taped τ) := by
  have := (h []).2
  rw [List.append_nil, u.asked_bind] at this
  exact List.Subset.trans (List.subset_append_right _ _) this

theorem run_bind (x : StateT S Prg β) (f : β → StateT S Prg γ) (g : γ × S → Prg α) (s : S) :
    ((x >>= f).run s >>= g) = x.run s >>= fun y => (f y.1).run y.2 >>= g := by
  rw [StateT.run_bind, LawfulMonad.bind_assoc]
theorem Rest.step {x : StateT S Prg β} {f : β → StateT S Prg γ} {g : γ × S → Prg α} {s s' b}
    (h : Rest X p τ ((x >>= f).run s >>= g)) (u : Computes X (x.run s) (b, s')) : Rest X p τ ((f b).run s' >>= g) :=
  (h.of_eq (run_bind x f g s)).computes u
theorem computes_up {q : Prg β} {b} (h : Computes X q b) (D : RunState G) : Computes X ((up q : AtRunState G β).run D) (b, D) :=
  h.bind (computes_pure _)
theorem Rest.send {spread step} {f : _ → AtRunState G γ} {g : γ × RunState G → Prg α} {D : RunState G} {b}
    (h : Rest X p τ ((RunState.oneRound spread step >>= f).run D >>= g)) (u : Computes X (D.lively step).boarding b) :
    Rest X p τ (query (.trade (some (stow (some b)))) >>= fun got => (RunState.landing b spread got >>= f).run (D.lively step) >>= g) := by
  refine Rest.computes (q := (D.lively step).boarding) (f := fun b => query (.trade (some (stow (some b)))) >>= fun got =>
    (RunState.landing b spread got >>= f).run (D.lively step) >>= g) (h.of_eq ?_) u
  simp only [RunState.oneRound, LawfulMonad.bind_assoc, StateT.run_bind, up, StateT.run_lift, StateT.run_modify, StateT.run_get, pure_bind]

variable {s : Session G} {c : Option Cargo}
abbrev stepped (X : Tables) (s : Session G) (c : Option Cargo) : List Point :=
  asked X s.job.run.run (taped ((s.tape ++ c.toList).map Cargo.got))
theorem runs_taped {ρ : Prg (Ended G)} (h : Rest X s.job.run ((s.tape ++ c.toList).map Cargo.got) ρ) :
    Runs X (onTape s.job.run ((s.tape ++ c.toList).map Cargo.got)).run (stepped X s c) (some (exec X ρ.run (taped []))) := by
  have := (h []).1
  rw [List.append_nil] at this
  exact this ▸ runs_onTape _ _
theorem runOn_trade {b κ} (live : s.live = true) (sound : b.Sound (if b.kept then s.t.afterCommit else s.t)) (opened : s.opened = b.n)
    (h : Rest X s.job.run ((s.tape ++ c.toList).map Cargo.got) (query (.trade (some (stow (some b)))) >>= κ)) :
    Runs X (s.runOn c).run (stepped X s c) (some (true, Session.board { s with tape := s.tape ++ c.toList } b)) := by
  rw [Session.runOn, if_neg (by simp [live]), ← List.nil_append (stepped ..)]
  refine runs_bind (runs_taped h) ?_
  show Runs X (match (unstow (stow (some b)) : Option (Board G)) with
    | some b => if b.Sound (if b.kept then s.t.afterCommit else s.t) ∧ s.opened = b.n then (pure (true, Session.board { s with tape := s.tape ++ c.toList, live := true } b) : Mo _)
        else failure
    | none => failure).run _ _
  rw [unstow_stow]
  dsimp only
  rw [if_pos ⟨sound, opened⟩, ← live]; exact runs_pure _
theorem runOn_ready {D : RunState G} {P} (live : s.live = true) (same : D.l.task = s.t) (h : Rest X s.job.run ((s.tape ++ c.toList).map Cargo.got) (pure (.ready D P))) :
    Runs X (s.runOn c).run (stepped X s c)
      (some (true, { s with tape := s.tape ++ c.toList, live := false, ready := some (D, P), done := some .ready })) := by
  rw [Session.runOn, if_neg (by simp [live]), ← List.nil_append (stepped ..)]
  refine runs_bind (runs_taped h) ?_
  show Runs X (if D.l.task = s.t then (pure (true, { s with tape := s.tape ++ c.toList, live := false, ready := some (D, P), done := some .ready }) : Mo _) else failure).run _ _
  rw [if_pos same]; exact runs_pure _
theorem runOn_signed {y} (live : s.live = true) (h : Rest X s.job.run ((s.tape ++ c.toList).map Cargo.got) (pure (.signed y))) :
    Runs X (s.runOn c).run (stepped X s c)
      (some (true, { s with tape := s.tape ++ c.toList, live := false, done := some (.signed y) })) := by
  rw [Session.runOn, if_neg (by simp [live]), ← List.nil_append (stepped ..)]
  exact runs_bind (runs_taped h) (runs_pure _)
theorem runOn_halt {e} (live : s.live = true) (few : s.found.blamed.length ≤ 128)
    (h : Rest X s.job.run ((s.tape ++ c.toList).map Cargo.got) (halt e)) :
    Runs X (s.runOn c).run (stepped X s c) (some (false, { s with tape := s.tape ++ c.toList, live := false })) := by
  rw [Session.runOn, if_neg (by simp [live]), ← List.nil_append (stepped ..)]
  refine runs_bind (runs_taped h) ?_
  show Runs X (if s.found.blamed.length ≤ 128 then (pure (false, { s with tape := s.tape ++ c.toList, live := false }) : Mo _) else failure).run _ _
  rw [if_pos few]; exact runs_pure _
theorem runOn_found {y} (live : s.live = true) (few : (s.found.join y).blamed.length ≤ 128)
    (h : Rest X s.job.run ((s.tape ++ c.toList).map Cargo.got) (found y)) :
    Runs X (s.runOn c).run (stepped X s c)
      (some (false, { s with tape := s.tape ++ c.toList, live := false, found := s.found.join y })) := by
  rw [Session.runOn, if_neg (by simp [live]), ← List.nil_append (stepped ..)]
  refine runs_bind (runs_taped h) ?_
  show Runs X (if (s.found.join (unstow (stow y))).blamed.length ≤ 128 then
    (pure (false, { s with tape := s.tape ++ c.toList, live := false, found := s.found.join (unstow (stow y)) }) : Mo _) else failure).run _ _
  rw [unstow_stow, if_pos few]; exact runs_pure _
end Refine.MoulinMajorityFull.Coordinator
