import MoulinHelped.Adaptive.Counted.Proof.LawLined
/-! # The steps after the commit point keep the families of runs -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored.Lines
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority
variable {G : Setup} {α : Type} {F : Finset (Party G)} {w : World G} {S : Spoke G} {e : ℕ → List (Broadcast G)} {s : State G} {a : OnlineRun G} {c : ℕ}

/-- The families of runs at the state s. -/
abbrev At (F : Finset (Party G)) (w : World G) (s : State G) (S : Spoke G) (e : ℕ → List (Broadcast G)) : Prop :=
  Line F w (skel s.runs) s.fast.waits (marked s) S e
theorem sure_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (g : (x : Q) → Prog Q' R' (R x)) (h : Sure P p) :
    Sure P (p.via g) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨y.via g, (via_map ..).symm⟩
theorem bare_bind {p : PostCommit G α} {f : α → PostCommit G (Option ReadyBatch)} (h : ∀ a, Bare (f a)) : Bare (p.bind f) := by
  induction p with
  | done a => exact h a
  | fail => trivial
  | send _ _ ih => exact ih
  | ask _ _ ih => exact ih
variable [Bad]
theorem left_four (t : Task G) (i : Party G) (p : ReadyBatch) (ts : List ℕ) (m : Bytes) : Left (fastSigning t i p ts m) 4 := by
  refine fun mu => ⟨by decide, fun _ _ => trivial, fun r pick => ?_⟩
  simp only [PartySteps.bind, require]
  split_ifs
  · exact ⟨by decide, fun _ _ => trivial, fun _ => ⟨by decide, fun _ _ => trivial, fun _ => ⟨by decide, nofun, fun _ => trivial⟩⟩⟩
  · trivial
theorem sure_serve (a : OnlineRun G) (x : Ask) : Sure (fun r => r.2.runs = s.runs ∧ r.2.fast = s.fast) (up (G := G) (viaIdeal (s.serve a x))) := by
  refine sure_via _ (sure_via _ ?_)
  cases x <;> first | exact .pure ⟨rfl, rfl⟩ | exact (Sure.any _).map fun _ _ => ⟨rfl, rfl⟩
theorem sure_ahead (a : OnlineRun G) (x : Step) : Sure (fun s' => skel s'.runs = skel s.runs ∧ s'.fast = s.fast) (ahead a x s) := by
  unfold ahead
  split
  swap; · exact .pure ⟨rfl, rfl⟩
  refine (Sure.any _).bind ?_
  rintro (_ | y) -; · exact .pure ⟨rfl, rfl⟩
  dsimp only
  split_ifs <;> exact (Sure.any _).bind fun M _ => (Sure.any _).bind fun v _ => (Sure.any _).bind fun _ _ =>
    .pure ⟨skel_map fun b => by split_ifs <;> rfl, rfl⟩
theorem line_settle (p : PostCommit G (Option ReadyBatch)) (s : State G) (h : At F w s S e) (u : Busy F (skel s.runs) s.fast.waits e c a)
    (res : a.result.join = none) (wait : a.wait = none) (dry : e c ≠ [] → Bare p) : Sure (fun r => At F w r.2 S e) (State.settle hooks c p s) := by
  obtain ⟨b, hb, rfl⟩ := skel_some u.1
  induction p generalizing s with
  | done x =>
    refine .pure ?_
    have := (h.put (a' := shorn (b.ready x)) u ⟨rfl, rfl, rfl, List.suffix_rfl, List.suffix_rfl⟩
      (fun n => ⟨by cases (show x = none from dry n); rfl, fun k m => nomatch wait.symm.trans m⟩) fun _ => wait).1
    rwa [← skel_set hb, ← show s.runs.modify c (·.ready x) = s.runs.set c (b.ready x) by rw [List.modify_eq_set_getElem?, hb]; rfl] at this
  | fail => exact .pure h
  | send f k ih =>
    simp only [State.settle, hb, Option.elim]
    refine (sure_ahead b f.step).bind fun s' ⟨q, q'⟩ => .pure ?_
    obtain ⟨b', hb', o⟩ := skel_some (q ▸ u.1 : skel s'.runs c = _)
    simp only [At, marked, hb', Option.getD_some, skel_set hb', q, q']
    rw [← o] at u res
    exact (h.put (a' := shorn (b'.send f (f.body b'.own.2) k s'.tags).1) u ⟨rfl, rfl, rfl, List.suffix_rfl, List.suffix_cons ..⟩
      (fun n => ⟨res, fun _ m => Option.some.inj m ▸ dry n⟩) fun n => absurd res n).1
  | ask x k ih =>
    simp only [State.settle, hb, Option.elim]
    exact (sure_serve b x).bind fun r ⟨q, q'⟩ => ih _ _ (by simpa only [At, marked, q, q'] using h) (fun n => dry n _) (q ▸ hb) (q ▸ q' ▸ u)
theorem line_enter (E : Entry G) (h : At F w s S e) (up : E.party ∉ F) (came : Came w ⟨E.party, E.transcript, (E.runNo, 0), [], none, none⟩)
    (lone : ∀ c b, skel s.runs c = some b → ¬ Kin b ⟨E.party, E.transcript, (E.runNo, 0), [], none, none⟩) :
    Sure (fun r => ∃ e, At F w r.2 S e) (State.enter hooks E s) := by
  have := h.add skel_free came up rfl rfl List.nil_suffix fun c b x k => absurd k (lone c b x)
  simp only [State.enter]
  split <;> exact (Sure.any _).bind fun _ _ => (line_settle _ _ (by rw [At, skel_push]; exact this.1) (by rw [skel_push]; exact this.2) rfl rfl
    fun n => absurd (update_self ..) n).mono fun _ x => ⟨_, x⟩
theorem line_open (h : At F w s S e) (c ts msg) : Sure (fun r => ∃ e, At F w r.2 S e) (State.open hooks c ts msg s) := by
  unfold State.open
  split
  swap; · exact .pure ⟨e, h⟩
  rename_i a ha
  split
  swap; · exact .pure ⟨e, h⟩
  rename_i pool hp
  split_ifs with q
  swap; · exact .pure ⟨e, h⟩
  have := h.open (r := { request := (ts, msg) }) (skel_get ha) hp skel_free q.1 q.2.2
  exact (line_settle _ _ (by simp only [At, skel_push, skel_set ha, List.length_set]; exact this.1)
    (by simp only [skel_push, skel_set ha, List.length_set]; exact this.2) rfl rfl fun _ => bare_bind fun _ => by exact rfl).map fun _ x => ⟨_, x⟩
theorem line_next (h : At F w s S e) (c r p) : Sure (fun r => At F w r.2 S e) (State.answer hooks (.next c r p) s) := by
  simp only [State.answer]
  split
  swap; · exact .pure h
  rename_i a ha
  split
  swap; · exact .pure h
  rename_i y hy
  have x := skel_get ha
  have waits : a.wait ≠ none := fun q => by simp [Run.take, q] at hy
  have res : a.result.join = none := by_contra fun q => waits ((h.idle c _ x).2 (.inr q))
  have := h.put (a' := shorn { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
    ⟨x, fun z m q => let ⟨_, o, u, _⟩ := h.waits z m; waits (Option.some.inj ((q ▸ o).symm.trans x) ▸ u.2.2.1 :),
      fun m => waits ((h.idle c _ x).2 (.inl m)), fun z c' b n o k => waits ((h.pair c c' _ b x o n.symm k).1 z).1⟩
    ⟨rfl, rfl, rfl, List.suffix_cons .., List.suffix_rfl⟩ (fun _ => ⟨res, nofun⟩) fun _ => rfl
  rw [← skel_set ha] at this
  cases y with
  | inl _ => exact .pure this.1
  | inr q =>
    obtain ⟨k, f, m, hk, -, -, rfl⟩ := take_inr.1 hy
    exact line_settle _ _ this.1 this.2 res rfl fun n => ((h.stem c _ x).2 n).2 k hk _ _
end MoulinHelped.Adaptive.Stored.Lines
