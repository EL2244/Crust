import MoulinMajority.Adaptive.Proof.SplitDefs
import MoulinMajority.Adaptive.Proof.Sane
/-! # The moves of the game with falls, written out -/
open MoulinMajority.ResharingField MoulinMajority.Adaptive.ResharingField
noncomputable section
namespace MoulinMajority.Adaptive.Apart
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Hand (nextOf RowsAt WholeAt)
open scoped ENNReal
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Up (fixed_bind fixed_map fixed_pure fixed_call fixed_sample)
variable {G : Setup} {g : Oracles} {z z' : Stand G}

section
variable [Bad]
/-- The surroundings of the game's own steps. -/
abbrev realMode : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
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
end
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
    show PMF.map _ ((fixed g (State.answer (plainHooks fun _ => drawWideMask) (.next c r p) z.s)).bind _) = _
    rw [Hand.fixed_next, PMF.pure_bind]
    exact PMF.pure_map ..
  | .move (.online (.sign c ts msg)) =>
    show fixed g ((fun r => (r.1.1, { z with s := r.2, opened := z.opened ++ r.1.2 })) <$> State.open realHooks c ts msg z.s) = _
    rw [fixed_map, fixed_open]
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
  | reply c r p a k w v y ha hk hw hv hy =>
    refine .inr ((Stand.move_steps realHooks realMode (.reply c r p) z).fixed g y ?_)
    rw [show z.move realHooks realMode (.reply c r p) = z.answer (.move (.reply c r p)) from rfl, plays_eq]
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
theorem more_ends (s : State G) (c : ℕ) (a : OnlineRun G) (p) : More s (s.ends g c a p).2 := by
  let _ : Bad := ⟨fun _ => False⟩
  refine ⟨?_, ends_stored s c a p ▸ called_stored a _ s⟩
  rcases Hand.ends_tags g s c a p with h | ⟨_, _, -, -, h⟩ <;> rewrite [h]
  exacts [fun _ x => x, List.subset_cons_self ..]
theorem more_enter (e : Entry G) (s : State G) (u : Vals) : More s (enterOf g e s u).2 := more_ends (s.add (e.run s u)) ..
theorem more_next [Bad] (s : State G) (c r p) : More s (nextOf g s c r p).2 := by
  unfold nextOf
  rcases s.runs[c]? with _ | a
  · exact .refl s
  dsimp only
  rcases a.take s.tags (fun _ => False) r p with _ | x | P
  exacts [.refl s, .refl s, more_ends { s with runs := s.runs.set c (Hand.heard a r) } ..]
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
end MoulinMajority.Adaptive.Apart
