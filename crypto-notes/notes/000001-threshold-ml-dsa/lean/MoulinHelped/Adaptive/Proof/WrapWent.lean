import MoulinHelped.Adaptive.Proof.WrapPlays
import MoulinHelped.Adaptive.Proof.Sane
import MoulinHelped.Adaptive.Proof.WrapBothPlan
/-! # The moves of the game with falls, written out -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample)
variable {G : Setup} {g : Oracles} {z z' : Stand G}

section
variable [Bad]
/-- The surroundings of the game's own steps. -/
abbrev realMode : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
/-- The rounds of four in the game. -/
abbrev realRounds : Rounds G X := ⟨fun _ => sample (unif _), fun π a f x s => pure (s.roundOn π a f x)⟩
omit [Bad] in
theorem fixed_seq {α β : Type} (p : StateT (State G) X α) (f : α → StateT (State G) X β) (s : State G) :
    fixed g ((p >>= f) s) = (fixed g (p s)).bind fun r => fixed g (f r.1 r.2) := fixed_bind ..
theorem fixed_enter (e : Entry G) (s : State G) : fixed g (State.enter realHooks e s) = (wideLaw g e).map (enterOf g e s) := by
  have law : fixed g (e.draw realHooks) = wideLaw g e := by
    unfold Entry.draw wideLaw; cases e.transcript.task <;> rfl
  rw [enter_eq, fixed_bind, law]
  exact congrArg (wideLaw g e).bind (funext fun u => fixed_settle g (fun _ => drawWideMask) _ _ (add_get ..))
theorem fixed_drawn (w : World G) (d : Transcript G) (s : State G) : fixed g (w.drawn realMode d s) = (w.draw d).map (·, s) := by
  unfold World.drawn World.draw
  cases d.sid with
  | none => exact (PMF.pure_map (·, s) w).symm
  | some I =>
    dsimp only
    split_ifs
    · exact (PMF.pure_map (·, s) w).symm
    · rw [map_eq_pure_bind, fixed_seq, PMF.map_comp]
      show (fixed g ((·, s) <$> (sample (unif (Table G)) : X _))).bind _ = _
      rw [fixed_map, fixed_sample, PMF.bind_map]; rfl
theorem fixed_dithers (w : World G) (a : PrepRun G) (r : Broadcast G) (s : State G) :
    fixed g ((if Draws a then (realMode (G := G)).dither w (took a r) else pure a.own.2) s) = (dithers a).map (·, s) := by
  unfold dithers
  split_ifs
  · show fixed g ((fun v => (nth v, s)) <$> (sample (each 64 fun _ => dither a.transcript.task.roundingRow) : X _)) = _
    rw [fixed_map, fixed_sample, PMF.monad_map_eq_map, PMF.map_comp]; rfl
  · exact (PMF.pure_map (·, s) a.own.2).symm
theorem fixed_next (s : State G) (c r p) : fixed g (State.answer realHooks (.next c r p) s) = PMF.pure (nextOf g s c r p) := by
  rw [answer_next, nextOf]
  rcases h : s.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.take s.tags (fun _ => False) r p with _ | x | P
  exacts [rfl, rfl, fixed_settle g (fun _ => drawWideMask) P _ (put_get h _)]
theorem fixed_open (s : State G) (c ts msg) : fixed g (State.open realHooks c ts msg s) = PMF.pure (openOf g s c ts msg) := by
  unfold State.open openOf
  rcases h : s.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.result with _ | _ | pool
  · rfl
  · rfl
  · dsimp only
    split_ifs
    · rw [fixed_map]
      refine (congrArg (PMF.map _) (fixed_settle g (fun _ => drawWideMask) (a := a.wave ts msg) _ _ (by simp [OnlineRun.wave]))).trans ?_
      exact PMF.pure_map ..
    · rfl
theorem fixed_pad (l a f x) (s : State G) : fixed g ((realRounds.hooks realHooks).pad a f x s l) = padOf l a f x s := by
  unfold padOf
  simp only [Rounds.hooks]
  rcases l.lookup a.transcript with _ | π
  · simp only [Option.elim, bind_map_left, map_pure, fixed_bind, fixed_sample, PMF.map_comp]
    split_ifs <;> rfl
  · simp only [Option.elim, pure_bind, map_pure]
    refine Eq.trans ?_ (PMF.pure_map _ (π, l)).symm
    split_ifs <;> rfl
theorem fixed_three {c : ℕ} {a : OnlineRun G} (x : Vals) (l) (p : PostCommit G Unit) : ∀ s : State G, s.runs[c]? = some a →
    fixed g (State.fastSettle (realRounds.hooks realHooks) c x p s l) = briefOf g l s c a x p := by
  induction p with
  | done b => intro s _; rfl
  | fail => intro s _; rfl
  | send f k _ =>
    intro s h
    simp only [State.fastSettle, h, Option.elim]
    show fixed g (StateT.run (_ <$> _) l) = _
    rw [StateT.run_map, fixed_map]
    exact congrArg (PMF.map _) (fixed_pad l a f x s)
  | ask y k ih =>
    intro s h
    simp only [State.fastSettle, h, Option.elim]
    show fixed g (((·, l) <$> s.serve a y) >>= _) = _
    rw [bind_map_left, fixed_bind, fixed_serve, PMF.pure_bind]
    exact ih _ _ (by rw [did_runs]; exact h)
theorem shortened_get (s : State G) (c a pool ts msg) : (shortened s c a pool ts msg).runs[s.runs.length]? = some (a.short ts msg) :=
  briefed_get s c a pool ts msg
theorem brief_briefly {s : State G} {l c a x p y} (h : y ∈ (briefOf g l s c a x p).support) : s.Briefly g c a p y.1 := by
  unfold briefOf at h
  unfold State.Briefly
  generalize p.head g = q at h
  cases q with
  | send f k =>
    obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    refine ⟨r.1.1, r.1.2, ?_, rfl⟩
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    dsimp only
    split_ifs with t
    exacts [paid_formed _ a f _ _ _, paid_none t]
  | _ => exact congrArg Prod.fst ((PMF.mem_support_pure_iff ..).1 h)
end
theorem fixed_fourOf (c ts msg x) : fixed g (z.answer (.move (.online (.fastSign c ts msg x)))) = fourOf g z c ts msg x := by
  let _ := Bad.of z.fallen
  show fixed g ((fun r => (r.1.1.1, { z with s := r.1.2, opened := z.opened ++ r.1.1.2, links := r.2 })) <$>
    State.openFour (realRounds.hooks realHooks) c ts msg x z.s z.links) = _
  have stay : fixed g ((fun r => (r.1.1.1, { z with s := r.1.2, opened := z.opened ++ r.1.1.2, links := r.2 })) <$>
      (pure (((.quiet, []), z.s), z.links) : X (((Response G × List (Party G × Task G × ℕ)) × State G) × _))) = pure (.quiet, z) := by
    rw [map_pure, List.append_nil]; rfl
  unfold State.openFour fourOf
  rcases h : z.s.runs[c]? with _ | a
  · exact stay
  dsimp only
  rcases a.result with _ | _ | pool
  · exact stay
  · exact stay
  dsimp only
  split_ifs
  · show fixed g (_ <$> StateT.run (_ <$> _) z.links) = _
    rw [StateT.run_map, Functor.map_map, fixed_map]
    exact congrArg (PMF.map _) (fixed_three x z.links _ _ (shortened_get ..))
  · exact stay
theorem fixed_onwardOf (c r x) : fixed g (z.answer (.move (.online (.fastNext c r x)))) = onwardOf g z c r x := by
  let _ := Bad.of z.fallen
  show fixed g ((fun r => (r.1.1, { z with s := r.1.2, links := r.2 })) <$>
    State.answer (realRounds.hooks realHooks) (.fastNext c r x) z.s z.links) = _
  rw [answer_onward, onwardOf]
  rcases h : z.s.runs[c]? with _ | a
  · rfl
  rcases z.s.fast.waits.lookup c with _ | k
  · rfl
  dsimp only
  rw [fixed_map, fixed_three x z.links _ _ (onward_get h r)]
theorem mem_of_lookup {β : Type _} {l : List (ℕ × β)} {c : ℕ} {k : β} (h : l.lookup c = some k) : (c, k) ∈ l := by
  obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 h
  simp [e]
theorem went_three {c ts msg x y} (h : y ∈ (fourOf g z c ts msg x).support) : Went g z y.2 := by
  let _ := Bad.of z.fallen
  have one (h : y ∈ (pure (.quiet, z) : PMF _).support) : Went g z y.2 := (PMF.mem_support_pure_iff ..).1 h ▸ .same
  unfold fourOf at h
  rcases ha : z.s.runs[c]? with _ | a <;> simp only [ha] at h
  · exact one h
  rcases hp : a.result with _ | _ | pool <;> simp only [hp] at h
  · exact one h
  · exact one h
  split_ifs at h
  · obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact .three _ _ _ (.opens c a pool ts msg _ ha hp (brief_briefly hu))
  · exact one h
theorem went_onward {c r x y} (h : y ∈ (onwardOf g z c r x).support) : Went g z y.2 := by
  let _ := Bad.of z.fallen
  unfold onwardOf at h
  split at h
  · rename_i a k ha hk
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact .three _ z.opened _ (.goes c a k r _ ha (mem_of_lookup hk) (brief_briefly hu))
  · exact (PMF.mem_support_pure_iff ..).1 h ▸ .same
theorem fixed_landed (w : World G) (c : ℕ) (a : PrepRun G) (k : PreCommit G (PrepResult G)) : letI := Bad.of z.fallen
    (fixed g (w.settle realMode c a k z.s)).map (fun r => (r.1.1, { z with w := r.1.2, s := r.2 })) = landed g z w c a k := by
  let _ := Bad.of z.fallen
  cases k with
  | fail => exact PMF.pure_map ..
  | send f k => exact PMF.pure_map ..
  | ask x _ => exact x.elim
  | done κ =>
    rw [settle_done]
    unfold landed
    dsimp only
    rcases hI : a.transcript.sid with _ | I
    · rw [pass_none (a := { a with result := some κ }) (h := hI)]; exact PMF.pure_map ..
    · rw [pass_eq (a := { a with result := some κ }) (h := hI), fixed_seq]
      have first : fixed g (World.firstAt realMode { w with runs := w.runs.set c { a with result := some κ } } I { a with result := some κ } κ z.s) =
          PMF.pure (passed { w with runs := w.runs.set c { a with result := some κ } } I, z.s) := by
        unfold World.firstAt passed
        split_ifs <;> rfl
      rw [first, PMF.pure_bind, map_eq_pure_bind, fixed_seq]
      show PMF.map _ ((fixed g (State.enter realHooks _ z.s)).bind _) = _
      rw [fixed_enter, PMF.bind_map, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun u => PMF.pure_map ..)

theorem plays_eq (x : Act G) (z : Stand G) : fixed g (z.answer x) = plays g z x := by
  let _ := Bad.of z.fallen
  have host_eq (x : Move G) : fixed g ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host realMode x (z.w, z.s)) =
      (fixed g (answer Task.plan realMode x z.w z.s)).map fun r => (r.1.1, { z with w := r.1.2, s := r.2 }) := by
    rw [host, Functor.map_map, fixed_map]; rfl
  match x with
  | .fall j => rfl
  | .move (.start j t) =>
    show fixed g ((fun r => (r.1.1, { z with w := r.1.2, s := r.2 })) <$> (begin realMode j t z.w).run z.s) = _
    rw [begin_eq, fixed_map]
    show PMF.map _ (PMF.pure _) = PMF.pure _
    rw [PMF.pure_map]
    simp only [Begins, corrupt_of]
    split_ifs with h
    exacts [congrArg _ (if_pos h).symm, congrArg _ (if_neg h).symm]
  | .move .look => exact (host_eq .look).trans (PMF.pure_map ..)
  | .move (.abort c) =>
    refine (host_eq (.abort c)).trans ?_
    rw [answer_stop]
    refine (PMF.pure_map ..).trans (congrArg PMF.pure ?_)
    cases z.w.runs[c]? <;> rfl
  | .move (.reply c r p) =>
    refine (host_eq (.reply c r (z.names c p))).trans ?_
    unfold plays
    dsimp only
    rcases hc : z.w.runs[c]? with _ | a
    · rw [answer_reply_none (h := by simp [World.hears, hc])]; exact PMF.pure_map ..
    rcases hh : z.w.hears c r (z.names c p) with _ | x | k
    · rw [answer_reply_none (h := hh)]; exact PMF.pure_map ..
    · rw [answer_reply_word (ha := hc) (h := hh)]; exact PMF.pure_map ..
    · rw [answer_reply (ha := hc) (h := hh), fixed_seq, fixed_drawn, PMF.bind_map, PMF.map_bind]
      refine congrArg (PMF.bind _) (funext fun w => ?_)
      show PMF.map _ (fixed g ((_ >>= _ : StateT (State G) X _) z.s)) = _
      rw [fixed_seq, fixed_dithers, PMF.bind_map, PMF.map_bind]
      exact congrArg (PMF.bind _) (funext fun v => fixed_landed ..)
  | .move (.online (.ora y)) => exact (host_eq (.online (.ora y))).trans (PMF.pure_map ..)
  | .move (.online .look) => exact (host_eq (.online .look)).trans (PMF.pure_map ..)
  | .move (.online (.next c r p)) =>
    refine (host_eq (.online (.next c r p))).trans ?_
    rw [answer_after, map_eq_pure_bind, fixed_seq]
    show PMF.map _ ((fixed g (State.answer realHooks (.next c r p) z.s)).bind _) = _
    rw [fixed_next, PMF.pure_bind]
    exact PMF.pure_map ..
  | .move (.online (.sign c ts msg)) =>
    show fixed g ((fun r => (r.1.1, { z with s := r.2, opened := z.opened ++ r.1.2 })) <$> State.open realHooks c ts msg z.s) = _
    rw [fixed_map, fixed_open]
    exact PMF.pure_map ..
  | .move (.online (.fastSign c ts msg x)) => exact fixed_fourOf ..
  | .move (.online (.fastNext c r x)) => exact fixed_onwardOf ..
  | .move (.online (.peek c r)) =>
    refine (host_eq (.online (.peek c r))).trans ?_
    rw [answer_after, map_eq_pure_bind, fixed_seq]
    show PMF.map _ ((fixed g (State.answer (plainHooks fun _ => drawWideMask) (.peek c r) z.s)).bind _) = _
    rw [fixed_peek, PMF.pure_bind]
    exact PMF.pure_map ..
theorem went_of {x : Act G} {y} (h : y ∈ (plays g z x).support) : Went g z y.2 := by
  let _ := Bad.of z.fallen
  have one {β : Type} {y y' : β × Stand G} (h : y ∈ (PMF.pure y').support) (w : Went g z y'.2) : Went g z y.2 :=
    (PMF.mem_support_pure_iff ..).1 h ▸ w
  match x with
  | .fall j => refine one h ?_; split_ifs with m; exacts [.fall j m, .same]
  | .move (.start j t) => refine one h ?_; split_ifs with m; exacts [.start j t m, .same]
  | .move .look => exact one h .same
  | .move (.abort c) =>
    refine one h ?_
    rcases hc : z.w.runs[c]? with _ | a
    exacts [.same, .stop c a hc]
  | .move (.reply c r p) =>
    unfold plays at h
    dsimp only at h
    split at h
    · rename_i a k ha hk
      obtain ⟨w, hw, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      obtain ⟨v, hv, h⟩ := (PMF.mem_support_bind_iff ..).1 h
      exact .reply c r p a k w v y ha hk hw hv h
    · rename_i a x ha _
      exact one h (.stop c a ha)
    · exact one h .same
  | .move (.online (.ora _)) => exact one h .same
  | .move (.online .look) => exact one h .same
  | .move (.online (.next c r p)) => exact one h (.next c r p)
  | .move (.online (.sign c ts msg)) => exact one h (.sign c ts msg)
  | .move (.online (.fastSign ..)) => exact went_three h
  | .move (.online (.fastNext ..)) => exact went_onward h
  | .move (.online (.peek ..)) => exact one h .same
/-- A move is a fall or one step of the state before the commit point. -/
theorem Went.steps (h : Went g z z') : (∃ j, z.May j ∧ z' = z.without j) ∨ z.Steps z' := by
  let _ := Bad.of z.fallen
  cases h with
  | same => exact .inr ⟨rfl, .same⟩
  | fall j m => exact .inl ⟨j, m, rfl⟩
  | start j t b => exact .inr ⟨rfl, .begun b.1 (by rw [corrupt_of]; exact b.2.1) b.2.2.1⟩
  | stop c a ha => exact .inr ⟨rfl, .quiet ha⟩
  | next => exact .inr ⟨rfl, .same⟩
  | sign => exact .inr ⟨rfl, .same⟩
  | three => exact .inr ⟨rfl, .same⟩
  | reply c r p a k w v y ha hk hw hv hy =>
    refine .inr ((Stand.move_steps realHooks realMode realRounds (.reply c r p) z).fixed g y ?_)
    rw [show z.move realHooks realMode realRounds (.reply c r p) = z.answer (.move (.reply c r p)) from rfl, plays_eq]
    unfold plays
    simp only [ha, hk]
    exact (PMF.mem_support_bind_iff ..).2 ⟨w, hw, (PMF.mem_support_bind_iff ..).2 ⟨v, hv, hy⟩⟩
theorem Went.tidy (h : Went g z z') (hz : z.Tidy) : z'.Tidy := by
  rcases h.steps with ⟨j, m, rfl⟩ | s
  exacts [hz.without m, hz.step s]
theorem Went.fallen (h : Went g z z') : z.fallen ⊆ z'.fallen := by
  rcases h.steps with ⟨j, -, rfl⟩ | s
  · rw [Stand.fallen_without]; exact subset_insert ..
  · rw [Stand.fallen, Stand.fallen, s.1]

/-- Tags and stored shares are kept. -/
def More (s s' : State G) : Prop := s.tags ⊆ s'.tags ∧ s.stored ⊆ s'.stored
theorem More.refl (s : State G) : More s s := ⟨fun _ h => h, fun _ h => h⟩
theorem called_stored (a : OnlineRun G) : ∀ (l : List Ask) (s : State G), s.stored ⊆ (l.foldl (State.did g a) s).stored
  | [], _ => fun _ h => h
  | x :: l, s => fun _ h => called_stored a l _ (by cases x <;> first | exact h | exact List.mem_cons_of_mem _ h)
theorem ends_stored (s : State G) (c : ℕ) (a : OnlineRun G) (p) : (s.ends g c a p).2.stored = (s.called g a p).stored := by
  unfold State.ends; cases p.head g <;> rfl
theorem called_tags {β : Type} (s : State G) (a : OnlineRun G) (p : PostCommit G β) : (s.called g a p).tags = s.tags := by
  unfold State.called
  generalize p.asks g = l
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => exact (ih _).trans (by cases x <;> rfl)
theorem ends_tags (s : State G) (c : ℕ) (a : OnlineRun G) (p) : (s.ends g c a p).2.tags = s.tags ∨
    ∃ f k, p.head g = .send f k ∧ a.party ∈ f.echo ∧ (s.ends g c a p).2.tags = (a.party, a.transcript, (f.body a.own.2).entry) :: s.tags := by
  have e := called_tags (g := g) s a p
  unfold State.ends
  rcases p.head g with b | _ | ⟨f, k⟩ | _
  exacts [.inl e, .inl e, by
    by_cases h : a.party ∈ f.echo
    · exact .inr ⟨f, k, rfl, h, by simp only [State.sends, Run.send, if_pos h, e]⟩
    · exact .inl (by simp only [State.sends, Run.send, if_neg h, e]), .inl e]
theorem briefly_tags {s : State G} {c a p y} (h : s.Briefly g c a p y) : y.2.tags = s.tags := by
  unfold State.Briefly at h
  split at h
  · obtain ⟨v, _, ⟨_, _, _, _, -, rfl⟩, rfl⟩ := h; exact called_tags s a p
  · exact h ▸ called_tags s a p
theorem more_ends (s : State G) (c : ℕ) (a : OnlineRun G) (p) : More s (s.ends g c a p).2 := by
  let _ : Bad := ⟨fun _ => False⟩
  refine ⟨?_, ends_stored s c a p ▸ called_stored a _ s⟩
  rcases ends_tags (g := g) s c a p with h | ⟨_, _, -, -, h⟩ <;> rewrite [h]
  exacts [fun _ x => x, List.subset_cons_self ..]
theorem more_enter (e : Entry G) (s : State G) (u : Vals) : More s (enterOf g e s u).2 := more_ends (s.add (e.run s u)) ..
theorem more_next [Bad] (s : State G) (c r p) : More s (nextOf g s c r p).2 := by
  unfold nextOf
  rcases s.runs[c]? with _ | a
  · exact .refl s
  dsimp only
  rcases a.take s.tags (fun _ => False) r p with _ | x | P
  exacts [.refl s, .refl s, more_ends { s with runs := s.runs.set c (a.took r) } ..]
theorem more_open (s : State G) (c ts msg) : More s (openOf g s c ts msg).2 := by
  unfold openOf
  rcases s.runs[c]? with _ | a
  · exact .refl s
  dsimp only
  rcases a.result with _ | _ | pool
  · exact .refl s
  · exact .refl s
  dsimp only
  split_ifs
  exacts [more_ends { s with runs := s.runs.set c (a.left pool ts) ++ [a.wave ts msg] } .., .refl s]
theorem called_side {β : Type} (s : State G) (a : OnlineRun G) (p : PostCommit G β) : (s.called g a p).fast = s.fast := by
  unfold State.called
  generalize p.asks g = l
  induction l generalizing s with
  | nil => rfl
  | cons x l ih => exact (ih _).trans (by cases x <;> rfl)
/-- A step of four rounds writes no tag, changes the log of its run alone, and leaves one more wait at most. -/
theorem briefly_form {s : State G} {c a p y} (ha : s.runs[c]? = some a) (h : s.Briefly g c a p y) : y.2.tags = s.tags ∧
    y.2.stored = (s.called g a p).stored ∧ (∃ L, y.2.runs = s.runs.set c { a with log := L }) ∧
    ∀ u ∈ y.2.fast.waits, u ∈ s.fast.waits ∨ u.1 = c ∧ ∃ f, p.head g = .send f u.2 := by
  let _ : Bad := ⟨fun _ => False⟩
  refine ⟨briefly_tags h, ?_⟩
  unfold State.Briefly at h
  split at h
  · rename_i f k e
    obtain ⟨v, _, ⟨_, _, _, _, -, rfl⟩, rfl⟩ := h
    refine ⟨rfl, ⟨_, congrArg (List.set · c _) (called_runs g s a p)⟩, fun u hu => ?_⟩
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [.inr ⟨rfl, f, e⟩, .inl (called_side (g := g) s a p ▸ hu)]
  · subst h
    refine ⟨rfl, ⟨a.log, (called_runs g s a p).trans (List.ext_getElem? fun n => ?_)⟩, fun u hu => .inl (called_side (g := g) s a p ▸ hu)⟩
    rw [List.getElem?_set]; split_ifs with x y
    exacts [x ▸ ha, absurd (List.getElem?_eq_some_iff.1 ha).1 y, rfl]
theorem Short.tags {s s' : State G} (h : Short g s s') : s'.tags = s.tags := by
  let _ : Bad := ⟨fun _ => False⟩
  cases h with
  | opens c a pool ts msg y _ _ h => exact (briefly_form (shortened_get ..) h).1
  | goes c a k r y ha _ h => exact (briefly_form (onward_get ha r) h).1
theorem Short.more {s s' : State G} (h : Short g s s') : More s s' := by
  let _ : Bad := ⟨fun _ => False⟩
  refine ⟨h.tags ▸ fun _ => id, ?_⟩
  cases h with
  | opens c a pool ts msg y _ _ h => exact (recs_briefly g h :)
  | goes c a k r y _ _ h => exact (recs_briefly g h :)
theorem passed_tables (w : World G) (I : SessionId G) : (passed w I).tables = w.tables := by unfold passed; split_ifs <;> rfl
theorem passed_runs (w : World G) (I : SessionId G) : (passed w I).runs = w.runs := by unfold passed; split_ifs <;> rfl
/-- What the end of a reply leaves. -/
theorem landed_keeps {w : World G} {c a k y} (h : y ∈ (landed g z w c a k).support) :
    y.2.falls = z.falls ∧ y.2.w.tables = w.tables ∧ More z.s y.2.s := by
  cases k with
  | ask x _ => exact x.elim
  | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, .refl _⟩
  | send f k => obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, .refl _⟩
  | done κ =>
    unfold landed at h
    dsimp only at h
    rcases hI : a.transcript.sid with _ | I <;> rw [hI] at h
    · obtain rfl := (PMF.mem_support_pure_iff ..).1 h; exact ⟨rfl, rfl, .refl _⟩
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
      exact ⟨rfl, passed_tables .., more_enter ..⟩
theorem draw_tables {w w' : World G} {d : Transcript G} (h : w' ∈ (w.draw d).support) : w' = w ∨
    ∃ I T, d.sid = some I ∧ ¬ (w.tables.lookup I).isSome ∧ w' = { w with tables := (I, T) :: w.tables } := by
  unfold World.draw at h
  rcases hd : d.sid with _ | I <;> rw [hd] at h
  · exact .inl ((PMF.mem_support_pure_iff ..).1 h)
  dsimp only at h
  split_ifs at h with x
  · exact .inl ((PMF.mem_support_pure_iff ..).1 h)
  · obtain ⟨T, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
    exact .inr ⟨I, T, rfl, x, rfl⟩
theorem Went.more (h : Went g z z') : More z.s z'.s := by
  cases h with
  | next c r p => exact @more_next G g (Bad.of z.fallen) _ c r p
  | sign c ts msg => exact more_open ..
  | three s o π h => exact h.more
  | reply c r p a k w v y _ _ _ _ hy => exact (landed_keeps hy).2.2
  | _ => exact .refl _
theorem Went.tags (h : Went g z z') : z.s.tags ⊆ z'.s.tags := h.more.1
theorem Went.stored (h : Went g z z') : z.s.stored ⊆ z'.s.stored := h.more.2
theorem Went.tables (h : Went g z z') : z.w.tables <:+ z'.w.tables := by
  cases h with
  | reply c r p a k w v y _ _ hw _ hy =>
    rw [(landed_keeps hy).2.1]
    rcases draw_tables hw with rfl | ⟨I, T, -, -, rfl⟩
    exacts [List.suffix_rfl, List.suffix_cons ..]
  | _ => exact List.suffix_rfl
/-- The place of a session among the drawn streams stays. -/
theorem Went.session (h : Went g z z') {k : ℕ} {I : SessionId G} (hI : sessionAt z.w k = some I) : sessionAt z'.w k = some I := by
  obtain ⟨l, e⟩ := h.tables
  unfold sessionAt at hI ⊢
  rw [← e, List.reverse_append, List.map_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hI).1, hI]
/-- The stored share that a party reads for a resharing is one of its stored shares. -/
theorem share_mem {s : State G} {S key ρ j v} (hj : j ∈ S) (h : (j, key, v) ∈ s.stored) :
    (j, key, (s.share (.reshare S key ρ) j).getD 0) ∈ s.stored := by
  have e : s.share (.reshare S key ρ) j = (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) := if_pos hj
  rcases hy : s.stored.find? fun y => y.1 = j ∧ y.2.1 = key with _ | y
  · exact absurd (List.find?_eq_none.1 hy _ h) (by simp)
  · have p := List.find?_some hy
    simp only [decide_eq_true_eq] at p
    rw [e, hy, ← p.1, ← p.2]
    exact List.mem_of_find?_eq_some hy
/-- A party that may begin a resharing holds a share of its key. -/
theorem mem_of_share {s : State G} {S key ρ j} (hj : j ∈ S) (h : (s.share (.reshare S key ρ) j).isSome) : ∃ v, (j, key, v) ∈ s.stored := by
  have e : s.share (.reshare S key ρ) j = (s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2) := if_pos hj
  rw [e, Option.isSome_map, List.find?_isSome] at h
  obtain ⟨y, hy, p⟩ := h
  simp only [decide_eq_true_eq] at p
  exact ⟨y.2.2, by rw [← p.1, ← p.2]; exact hy⟩

/-! ## The runs of fallen parties have ended -/
def Gone (F : Finset (Party G)) (s : State G) : Prop := (∀ b ∈ s.runs, b.party ∈ F → b.wait = none ∧ b.result = none) ∧
  ∀ y ∈ s.fast.waits, ∃ a, s.runs[y.1]? = some a ∧ a.party ∉ F
section
variable {F : Finset (Party G)} {s s' : State G} {c : ℕ} {a b : OnlineRun G}
theorem Gone.set (h : Gone F s) (hc : s.runs[c]? = some a) (hb : b.party ∉ F) (e : s'.runs = s.runs.set c b)
    (hw : ∀ u ∈ s'.fast.waits, u ∈ s.fast.waits ∨ u.1 = c) : Gone F s' := by
  have here : s'.runs[c]? = some b := e ▸ List.getElem?_set_self (List.getElem?_eq_some_iff.1 hc).1
  refine ⟨fun x hx hF => ?_, fun u hu => ?_⟩
  · rcases List.mem_or_eq_of_mem_set (e ▸ hx) with hx | rfl
    exacts [h.1 x hx hF, absurd hF hb]
  · by_cases q : u.1 = c
    · exact ⟨b, q ▸ here, hb⟩
    · obtain ⟨x, hx, o⟩ := h.2 u ((hw u hu).resolve_right q)
      exact ⟨x, by rw [e, List.getElem?_set_ne (Ne.symm q), hx], o⟩
theorem Gone.add (h : Gone F s) (ha : a.party ∉ F) : Gone F (s.add a) := by
  refine ⟨fun x hx hF => ?_, fun u hu => ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    exacts [h.1 x hx hF, absurd (List.mem_singleton.1 hx ▸ hF) ha]
  · obtain ⟨x, hx, o⟩ := h.2 u hu
    exact ⟨x, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hx).1).trans hx, o⟩
theorem Gone.put (h : Gone F s) (hc : s.runs[c]? = some a) (hb : b.party ∉ F) : Gone F (s.put c b) := h.set hc hb rfl fun _ => .inl
theorem Gone.ends (h : Gone F s) (hc : s.runs[c]? = some a) (ha : a.party ∉ F) (p) : Gone F (s.ends g c a p).2 := by
  let _ : Bad := ⟨fun _ => False⟩
  have e := called_runs g s a p
  have e' := called_side (g := g) s a p
  have same : Gone F (s.called g a p) := by unfold Gone; rw [e, e']; exact h
  unfold State.ends
  rcases p.head g with b | _ | ⟨f, k⟩ | _
  · exact h.set (b := a.ready b) hc ha (by simp only [e]; rw [List.modify_eq_set_getElem?, hc]; rfl) fun u hu => .inl (e' ▸ hu)
  · exact same
  · exact same.set (b := (a.send f (f.body a.own.2) k (s.called g a p).tags).1) (e ▸ hc) ha rfl fun _ => .inl
  · exact same
theorem Gone.briefly {p y} (h : Gone F s) (hc : s.runs[c]? = some a) (ha : a.party ∉ F) (hy : s.Briefly g c a p y) : Gone F y.2 := by
  obtain ⟨-, -, ⟨L, e⟩, hw⟩ := briefly_form hc hy
  exact h.set (b := { a with log := L }) hc ha e fun u hu => (hw u hu).imp_right (·.1)
theorem Gone.ready {pool} (h : Gone F s) (hc : s.runs[c]? = some a) (e : a.result = some pool) : a.party ∉ F := fun hF => by
  cases e.symm.trans (h.1 a (List.mem_of_getElem? hc) hF).2
end
theorem take_waits [Bad] {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags apart r p y} (h : a.take tags apart r p = some y) : a.wait ≠ none :=
  fun e => by simp [Run.take, e] at h
theorem Went.gone (h : Went g z z') (hz : z.Tidy) (gone : Gone z.fallen z.s) : Gone z'.fallen z'.s := by
  let _ := Bad.of z.fallen
  cases h with
  | same => exact gone
  | start => exact gone
  | stop => exact gone
  | fall j m =>
    rw [Stand.fallen_without]
    refine ⟨fun b hb hF => ?_, fun u hu => ?_⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
      split_ifs at hF ⊢ with q
      exacts [⟨rfl, rfl⟩, gone.1 a ha ((mem_insert.1 hF).resolve_left q)]
    · obtain ⟨hu, keep⟩ := List.mem_filter.1 hu
      obtain ⟨a, ha, o⟩ := gone.2 u hu
      have ne := of_decide_eq_true keep a ha
      exact ⟨a, by simp only [Stand.without, List.getElem?_map, ha, Option.map_some, if_neg ne], by simp [ne, o]⟩
  | next c r p =>
    show Gone z.fallen (nextOf g z.s c r p).2
    unfold nextOf
    rcases hc : z.s.runs[c]? with _ | a
    · exact gone
    dsimp only
    rcases ht : a.take z.s.tags (fun _ => False) r p with _ | y
    · exact gone
    have ha : a.party ∉ z.fallen := fun hF => take_waits ht (gone.1 a (List.mem_of_getElem? hc) hF).1
    rcases y with x | P
    exacts [gone.put hc ha, (gone.put (b := a.took r) hc ha).ends (put_get hc _) ha P]
  | sign c ts msg =>
    show Gone z.fallen (openOf g z.s c ts msg).2
    unfold openOf
    rcases hc : z.s.runs[c]? with _ | a
    · exact gone
    dsimp only
    rcases hp : a.result with _ | _ | pool
    · exact gone
    · exact gone
    dsimp only
    split_ifs
    · have ha := gone.ready hc hp
      exact Gone.ends (a := a.wave ts msg) ((gone.put (b := a.left pool ts) hc ha).add (a := a.wave ts msg) ha) (by simp [State.add, State.put]) ha _
    · exact gone
  | three s o π h =>
    cases h with
    | opens c a pool ts msg y hc hp hy =>
      have ha := gone.ready hc hp
      exact Gone.briefly ((gone.put (b := a.left pool ts) hc ha).add (a := a.short ts msg) ha) (shortened_get ..) ha hy
    | goes c a k r y hc hk hy =>
      obtain ⟨x, hx, ha⟩ := gone.2 _ hk
      cases hx.symm.trans hc
      exact Gone.briefly (gone.set (s' := z.s.onward c a r) (b := a.on r) hc ha rfl fun u hu => .inl (List.mem_of_mem_filter hu))
        (onward_get hc r) ha hy
  | reply c r p a k w v y hc hk _ _ hy =>
    have ha : a.party ∉ z.fallen := fun hF => by
      obtain ⟨x, hx, ht, -⟩ := hears_inr.1 hk
      cases hx.symm.trans hc
      exact take_waits ht (hz.idle a (List.mem_of_getElem? hc) (by rwa [corrupt_of]))
    cases k with
    | ask x _ => exact x.elim
    | fail => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact gone
    | send f k => obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact gone
    | done κ =>
      unfold landed at hy
      dsimp only at hy
      rcases hI : (heard a r (z.names c p) v).transcript.sid with _ | I <;> rw [hI] at hy
      · obtain rfl := (PMF.mem_support_pure_iff ..).1 hy; exact gone
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
        exact (gone.add ha).ends (add_get ..) ha _
/-- Each move of the game is one of those written out. -/
theorem realHost_went {x : Act G} {z : Stand G × Unit} {r} (h : r ∈ (realHost g x z).support) : Went g z.1 r.2.1 := by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h
  exact went_of (plays_eq x z.1 ▸ hy)
/-- A payoff may ask for any property that each move keeps. -/
theorem fallsOn_inv {α : Type} {P : Stand G → Prop} (init : P .init) (keep : ∀ z z', Went g z z' → P z → P z') {C : Finset (Party G)}
    {pay pay' : α → State G → ℝ≥0∞} (e : ∀ o z, P z → z.fallen = C → pay o z.s ≤ pay' o z.s) (A : Prog (Act G) Act.Reply α) :
    fallsOn g C pay A ≤ fallsOn g C pay' A := by
  refine Hop.val_le_rel (fun z z' : (Stand G × Unit) × Bool => z = z' ∧ P z.1.1) (fun o z z' h => ?_) (fun x z z' F F' h hF => ?_) A _ _ ⟨rfl, init⟩
  · obtain ⟨rfl, h⟩ := h
    split_ifs with c
    exacts [e o _ h c.2.1, le_rfl]
  · obtain ⟨rfl, h⟩ := h
    refine Hop.avg_le_avg fun r hr => hF _ _ _ ⟨rfl, ?_⟩
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact keep _ _ (realHost_went hy) h
theorem fallsOn_gone {α : Type} (C : Finset (Party G)) (pay : α → State G → ℝ≥0∞) (A : Prog (Act G) Act.Reply α) :
    fallsOn g C pay A ≤ fallsOn g C (fun o s => if Gone C s then pay o s else 0) A :=
  fallsOn_inv (P := fun z => z.Tidy ∧ Gone z.fallen z.s) ⟨Stand.tidy_init, (fun _ h => nomatch h), fun _ h => nomatch h⟩
    (fun _ _ h p => ⟨h.tidy p.1, h.gone p.1 p.2⟩) (fun _ _ p e => (if_pos (e ▸ p.2)).ge) A
end MoulinHelped.Adaptive.Apart
