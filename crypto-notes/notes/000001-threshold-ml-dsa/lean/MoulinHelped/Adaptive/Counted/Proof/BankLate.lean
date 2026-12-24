import MoulinHelped.Adaptive.Counted.Proof.BankSpoke
/-! # What a move adds to the state after the commit point -/
noncomputable section
namespace MoulinHelped.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {s s' s'' : State G} {l l' : List (Party G)} {k k' : ℕ}

theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (g : (x : Q) → Prog Q' R' (R x))
    (h : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact (leaves_any _).bind fun y _ => ih y (h y)
theorem _root_.MoulinHelped.Adaptive.Sure.leaves {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Sure P p) : Leaves P p := by
  obtain ⟨y, rfl⟩ := h
  exact .map _ (.of_forall (·.2) y)

/-- s' has the runs of s and new runs at the parties l, all shares of s, and at most k tags and k padded messages more. -/
def Grown (s s' : State G) (l : List (Party G)) (k : ℕ) : Prop := s'.runs.map (·.party) = s.runs.map (·.party) ++ l ∧
  s.stored <:+ s'.stored ∧ s'.tags.length ≤ s.tags.length + k ∧ ∃ u, u.length ≤ k ∧ s'.fast.marks = u ++ s.fast.marks
theorem Grown.refl (s : State G) : Grown s s [] k := ⟨(List.append_nil _).symm, List.suffix_refl _, Nat.le_add_right .., [], Nat.zero_le _, rfl⟩
theorem Grown.trans (h : Grown s s' l 0) (h' : Grown s' s'' [] k) : Grown s s'' l k := by
  obtain ⟨h₁, h₂, h₃, _ | _, g, e⟩ := h
  exacts [⟨by rw [h'.1, h₁, List.append_nil], h₂.trans h'.2.1, h'.2.2.1.trans (Nat.add_le_add_right h₃ _), (show s'.fast.marks = s.fast.marks from e) ▸ h'.2.2.2⟩, nomatch g]
theorem Grown.of (h : Grown s' s'' [] k) (e : s'.runs.map (·.party) = s.runs.map (·.party) ++ l) (e₁ : s'.stored = s.stored)
    (e₂ : s'.tags = s.tags) (e₃ : s'.fast.marks = s.fast.marks) : Grown s s'' l k :=
  Grown.trans ⟨e, e₁ ▸ List.suffix_refl _, (congrArg _ e₂).le, [], le_rfl, e₃⟩ h
theorem Grown.length (h : Grown s s' l k) : s'.runs.length = s.runs.length + l.length := by simpa using congrArg List.length h.1
/-- l' has the streams of l, and those of one new transcript at most. Each new message comes from a run with a number under c. -/
def Gained (c : ℕ) (l l' : Links G × Side G) : Prop := (∃ u, u.length ≤ 1 ∧ l'.1 = l.1 ++ u ∧ ∀ y ∈ u, y.1 ∉ l.1.map (·.1)) ∧
  ∀ d i, l'.2.spoke d i = l.2.spoke d i ∨ ∃ y, l'.2.spoke d i = some y ∧ y.1 < c
theorem Gained.refl (c : ℕ) (l : Links G × Side G) : Gained c l l := ⟨⟨[], Nat.zero_le _, (List.append_nil _).symm, nofun⟩, fun _ _ => .inl rfl⟩
theorem map_set {γ : Type} {f : α → γ} {u : List α} {c : ℕ} {a b : α} (h : u[c]? = some a) (e : f b = f a) : (u.set c b).map f = u.map f := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e, ← List.getElem_map f (h := by simpa using lt), List.set_getElem_self]
variable [Bad]
theorem grown_serve (a : OnlineRun G) (x : Ask) : Leaves (fun r => Grown s r.2 [] 0 ∧ r.2.runs = s.runs) (s.serve a x) := by
  cases x with
  | store key y => exact ⟨⟨(List.append_nil _).symm, List.suffix_cons .., le_rfl, [], le_rfl, rfl⟩, rfl⟩
  | report key => exact ⟨.refl s, rfl⟩
  | _ => exact .map _ (.of_forall (fun _ => by exact ⟨.refl s, rfl⟩) _)
theorem grown_ahead (a : OnlineRun G) (x : Step) : Leaves (Grown s · [] 0) (ahead a x s) := by
  have same : Leaves (Grown s · [] 0) (pure s : Over G (State G)) := .refl s
  unfold ahead
  split
  swap; · exact same
  refine (leaves_any _).bind ?_
  rintro (_ | y) -; · exact same
  dsimp only
  split_ifs <;> refine (leaves_any _).bind fun M _ => (leaves_any _).bind fun v _ => (leaves_any _).bind fun _ _ => ?_
  all_goals
    refine ⟨?_, List.suffix_refl _, le_rfl, [], le_rfl, rfl⟩
    rw [List.map_map, List.append_nil]; exact List.map_congr_left fun b _ => by dsimp only [comp]; split_ifs <;> rfl
theorem grown_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    Leaves (fun r => Grown s r.2 [] 1) (State.settle hooks c p s) := by
  induction p generalizing s with
  | done b =>
    refine ⟨List.ext_getElem? fun i => ?_, List.suffix_refl _, Nat.le_succ _, [], Nat.zero_le _, rfl⟩
    simp only [List.append_nil, List.getElem?_map, List.getElem?_modify]
    cases s.runs[i]? <;> simp only [Option.map_none, Option.map_some, Functor.map]
    split <;> rfl
  | fail => exact .refl s
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact .refl s
    | some a =>
      refine (grown_ahead a f.step).bind fun s' h => h.trans ⟨?_, List.suffix_refl _, ?_, [], Nat.zero_le _, rfl⟩
      · rw [List.append_nil]
        cases hb : s'.runs[c]? with
        | none => exact congrArg _ (List.set_eq_of_length_le (List.getElem?_eq_none_iff.1 hb))
        | some b => exact map_set hb rfl
      · dsimp only [Run.send]; split_ifs; exacts [le_rfl, Nat.le_succ _]
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact .refl s
    | some a => exact (leaves_via _ (leaves_via _ (grown_serve a x))).bind fun r h => (ih _ _).mono fun _ g => h.1.trans g
/-- The program adds one run and one tag at most. -/
def Grows (p : State G → Over G (α × State G)) : Prop := ∀ s, Leaves (fun r => ∃ l, l.length ≤ 1 ∧ Grown s r.2 l 1) (p s)
omit [Bad] in
theorem Grows.pure (a : α) : Grows (pure a : StateT (State G) (Over G) α) := fun s => ⟨[], Nat.zero_le _, .refl s⟩
omit [Bad] in
theorem Grows.after {p : Over G α} {f : α → StateT (State G) (Over G) β} (h : ∀ a, Grows (f a)) :
    Grows (((fun s => (·, s) <$> p : StateT (State G) (Over G) α)) >>= f) := fun s =>
  (Leaves.map (P := fun r => r.2 = s) _ (.of_forall (fun _ => rfl) p)).bind fun r e => e ▸ h r.1 r.2
omit [Bad] in
theorem Grows.map {p : StateT (State G) (Over G) α} (f : α → β) (h : Grows p) : Grows (f <$> p) := fun s => (h s).bind fun _ g => g
theorem grows_enter (e : Entry G) : Grows (State.enter hooks e) := fun s => by
  simp only [State.enter]
  split <;> exact (leaves_any _).bind fun _ _ => (grown_settle ..).mono fun _ h =>
    ⟨[e.party], le_rfl, h.of (by simp) rfl rfl rfl⟩
theorem grows_open (c ts msg) : Grows (State.open (G := G) hooks c ts msg) := fun s => by
  unfold State.open
  split
  swap; · exact Grows.pure _ s
  rename_i a ha
  split
  swap; · exact Grows.pure _ s
  split_ifs
  swap; · exact Grows.pure _ s
  exact .map _ ((grown_settle ..).mono fun _ h => ⟨[a.party], le_rfl,
    h.of (by rw [List.map_append, map_set ha (by rfl)]; rfl) rfl rfl rfl⟩)
theorem grows_next (c r p) : Grows (State.answer (G := G) hooks (.next c r p)) := fun s => by
  simp only [State.answer]
  split
  swap; · exact Grows.pure _ s
  rename_i a ha
  split
  swap; · exact Grows.pure _ s
  rename_i y _
  have h : Grown s { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } [] 0 :=
    ⟨by rw [List.append_nil]; exact map_set ha rfl, List.suffix_refl _, le_rfl, [], le_rfl, rfl⟩
  cases y with
  | inl x => exact ⟨[], Nat.zero_le _, h.trans (.refl _)⟩
  | inr q => exact (grown_settle ..).mono fun _ g => ⟨[], Nat.zero_le _, h.trans g⟩
theorem grows_reply (I : SessionId G) (w : World G) (c r p) : Grows (Adaptive.answer Task.plan (around I) (.reply c r p) w) := by
  have settle (W : World G) (b : PrepRun G) (q) : Grows (W.settle (around I) c b q) := by
    have enter (e : Entry G) : Grows ((around I).enter e) := fun s => (leaves_any _).bind fun e _ => grows_enter e s
    cases q with
    | send _ _ => exact .pure _
    | fail => exact .pure _
    | ask x _ => exact x.elim
    | done κ =>
      rw [settle_done]
      rcases hI : ({ b with result := some κ } : PrepRun G).transcript.sid with _ | J
      · rw [pass_none (h := hI)]; exact .pure _
      · rw [pass_eq (h := hI), World.firstAt]
        split_ifs
        · rw [pure_bind]; exact (enter _).map _
        · rw [bind_map_left]; exact .after fun _ => (enter _).map _
  rcases hh : w.hears c r p with _ | (x | q)
  · rw [answer_reply_none _ _ w hh]; exact .pure _
  · obtain ⟨a, ha⟩ := hears_inl hh
    rw [answer_reply_word _ _ w ha hh]; exact .pure _
  obtain ⟨a, ha, -, -⟩ := hears_inr.1 hh
  have rest (W : World G) : Grows ((if Draws a then (around I).dither W (took a r) else pure a.own.2) >>= fun v =>
      W.settle (around I) c (heard a r p v) q) := by
    split_ifs
    · exact .after fun _ => settle _ _ _
    · rw [pure_bind]; exact settle _ _ _
  rw [answer_reply _ _ w ha hh, World.drawn]
  split
  · split
    · rw [pure_bind]; exact rest _
    · rw [bind_map_left]; exact .after fun _ => rest _
  · rw [pure_bind]; exact rest _
theorem grown_round (w : World G) (i : ℕ) (a : OnlineRun G) (f x) (s : State G) (l : Links G × Side G) (lt : i < s.runs.length) :
    Leaves (fun r => (Grown s r.1.2 [] 1 ∧ r.1.2.runs = s.runs) ∧ Gained s.runs.length l r.2) (round w i a f x s l) := by
  have said (u n) : Leaves (fun r => (Grown s r.1.2 [] 1 ∧ r.1.2.runs = s.runs) ∧
      ∀ d p, r.2.spoke d p = n.spoke d p ∨ r.2.spoke d p = some (i, f)) (say i u a f x s n) := by
    unfold say
    dsimp only
    split_ifs
    on_goal 1 => refine (Leaves.map (P := fun r => r.2.spoke = n.spoke) _ (spoke_close ..)).bind fun r e => ?_
    all_goals
      refine ⟨⟨⟨(List.append_nil _).symm, List.suffix_refl _, Nat.le_succ _, [_], le_rfl, rfl⟩, rfl⟩, fun d p => ?_⟩
      simp only [update_apply, ite_apply]; grind
  refine (leaves_any _).bind fun v _ => ?_
  dsimp only
  generalize e : (if (l.1.lookup a.transcript).isSome then l else _) = l'
  have : Gained s.runs.length l l' ∧ l'.2.spoke = l.2.spoke := by
    rw [← e]
    by_cases old : (l.1.lookup a.transcript).isSome
    · rw [if_pos old]; exact ⟨.refl .., rfl⟩
    rw [if_neg old]
    refine ⟨⟨⟨[_], le_rfl, rfl, fun y hy => List.mem_singleton.1 hy ▸ fun m => old ?_⟩, fun _ _ => .inl rfl⟩, rfl⟩
    obtain ⟨y, m, e⟩ := List.mem_map.1 m
    exact List.lookup_isSome_iff.2 ⟨y, m, beq_iff_eq.2 e.symm⟩
  split
  exacts [.map _ ((said _ _).mono fun _ g => ⟨g.1, this.1.1, fun d p => (g.2 d p).imp (this.2 ▸ id) fun q => ⟨_, q, lt⟩⟩), ⟨⟨.refl s, rfl⟩, this.1⟩]
theorem grown_fast (w : World G) (i c : ℕ) (x) (p : PostCommit G Unit) (s : State G) (l : Links G × Side G) (lt : i < s.runs.length) :
    Leaves (fun r => Grown s r.1.2 [] 1 ∧ Gained s.runs.length l r.2) (State.fastSettle (shortHooks w i) c x p s l) := by
  induction p generalizing s with
  | done b => exact ⟨.refl s, .refl ..⟩
  | fail => exact ⟨.refl s, .refl ..⟩
  | send f k ih =>
    simp only [State.fastSettle]
    cases ha : s.runs[c]? with
    | none => exact ⟨.refl s, .refl ..⟩
    | some a =>
      refine (grown_round w i a f x s l lt).bind fun r g => ⟨⟨?_, g.1.1.2⟩, g.2⟩
      rw [List.append_nil, ← g.1.2]; exact map_set (a := a) (g.1.2 ▸ ha) rfl
  | ask y k ih =>
    simp only [State.fastSettle]
    cases ha : s.runs[c]? with
    | none => exact ⟨.refl s, .refl ..⟩
    | some a =>
      refine (Leaves.map (P := fun r => (Grown s r.1.2 [] 0 ∧ r.1.2.runs = s.runs) ∧ r.2 = l) _
        ((leaves_via _ (leaves_via _ (grown_serve a y))).mono fun _ g => ⟨g, rfl⟩)).bind ?_
      rintro ⟨r, _⟩ ⟨g, rfl⟩
      exact (ih r.1 r.2 (g.2 ▸ lt)).mono fun _ g' => ⟨g.1.trans g'.1, g.2 ▸ g'.2⟩
variable (s) (w : World G) (c : ℕ) (n : Links G × Side G)
theorem grows_openFour (ts msg x) : Leaves (fun r => Gained r.1.2.runs.length n r.2 ∧ ∃ l, l.length ≤ 1 ∧ Grown s r.1.2 l 1)
    (State.openFour (shortHooks w s.runs.length) c ts msg x s n) := by
  unfold State.openFour
  rcases ha : s.runs[c]? with _ | a; · exact ⟨.refl .., [], Nat.zero_le _, .refl s⟩
  dsimp only
  rcases a.result with _ | _ | pool
  iterate 2 exact ⟨.refl .., [], Nat.zero_le _, .refl s⟩
  dsimp only
  split_ifs
  swap; · exact ⟨.refl .., [], Nat.zero_le _, .refl s⟩
  exact (grown_fast _ _ _ _ _ _ _ (by simp)).bind fun _ h => ⟨h.1.length ▸ h.2, [a.party], le_rfl,
    h.1.of (by rw [List.map_append, map_set ha (by rfl)]; rfl) rfl rfl rfl⟩
theorem grows_fastNext (r x) : Leaves (fun r => Grown s r.1.2 [] 1 ∧ Gained r.1.2.runs.length n r.2)
    (State.answer (shortHooks w c) (.fastNext c r x) s n) := by
  simp only [State.answer]
  rcases ha : s.runs[c]? with _ | a; · exact ⟨.refl s, .refl ..⟩
  rcases s.fast.waits.lookup c with _ | k; · exact ⟨.refl s, .refl ..⟩
  exact (grown_fast _ _ _ _ _ _ _ (by simpa using (List.getElem?_eq_some_iff.1 ha).1)).mono fun _ h =>
    ⟨h.1.of (by rw [List.append_nil]; exact map_set ha rfl) rfl rfl rfl, h.1.length ▸ h.2⟩
omit [Bad] in
/-- A move adds one run after the commit point, one tag, one padded message and one table for pads at most, and keeps all shares. -/
theorem grows_move (x : Move G) (z : Stand G) (m : Side G) :
    Leaves (fun y : _ × Stand G × Side G => z.Steps y.2.1 ∧ (¬ Code.InFour x → y.2.1.links = z.links) ∧
      Gained y.2.1.s.runs.length (z.links, m) (y.2.1.links, y.2.2) ∧ ∃ l, l.length ≤ 1 ∧ Grown z.s y.2.1.s l 1) (answer (.move x) (z, m)) := by
  let _ := Bad.of z.fallen
  let P (y : Stand G) := y.links = z.links ∧ ∃ l, l.length ≤ 1 ∧ Grown z.s y.s l 1
  have slow (x : Move G) (h : Leaves (fun y => P y.2) (z.move hooks (around (session z.w x)) noRounds x)) :
      Leaves (fun y : x.Reply × Stand G × Side G => z.Steps y.2.1 ∧ (¬ Code.InFour x → y.2.1.links = z.links) ∧
        Gained y.2.1.s.runs.length (z.links, m) (y.2.1.links, y.2.2) ∧ ∃ l, l.length ≤ 1 ∧ Grown z.s y.2.1.s l 1)
        ((fun r => (r.1, r.2, m)) <$> z.move hooks (around (session z.w x)) noRounds x) :=
    .map _ (((z.move_steps _ _ _ x).leaves.and h).mono fun _ g => ⟨g.1, fun _ => g.2.1, g.2.1 ▸ .refl .., g.2.2⟩)
  have plain (I) (x : Move G) (h : Grows (Adaptive.answer Task.plan (around I) x z.w)) : Leaves (fun y : x.Reply × Stand G => P y.2)
      ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host (around I) x (z.w, z.s)) :=
    .map _ (.map _ ((h z.s).mono fun _ g => ⟨rfl, g⟩))
  match x with
  | .start j t =>
    refine slow (.start j t) (.map _ (Leaves.mono (P := fun r => ∃ l, l.length ≤ 1 ∧ Grown z.s r.2 l 1) ?_ fun _ g => ⟨rfl, g⟩))
    rw [begin_eq]; exact ⟨[], Nat.zero_le _, .refl _⟩
  | .online (.sign c ts msg) =>
    exact slow (.online (.sign c ts msg)) (.map _ ((grows_open c ts msg z.s).mono fun _ g => ⟨rfl, g⟩))
  | .online (.fastSign c ts msg x) =>
    exact .map _ ((grows_openFour z.s _ c (z.links, m) ts msg x).mono fun _ g => ⟨⟨rfl, .same⟩, (absurd rfl ·), g⟩)
  | .online (.fastNext c r x) =>
    exact .map _ ((grows_fastNext z.s _ c (z.links, m) r x).mono fun _ g => ⟨⟨rfl, .same⟩, (absurd rfl ·), g.2, [], Nat.zero_le _, g.1⟩)
  | .reply c r p => exact slow (.reply c r p) (plain _ (.reply c r (z.names c p)) (grows_reply _ _ _ _ _))
  | .abort c => exact slow _ (plain _ (.abort c) (by rw [answer_stop]; exact .pure _))
  | .look => exact slow _ (plain _ .look (.pure _))
  | .online (.ora y) => exact slow _ (plain _ (.online (.ora y)) (.map _ fun s => .map _ (.of_forall (fun _ => ⟨[], Nat.zero_le _, .refl s⟩) _)))
  | .online (.next c r p) => exact slow _ (plain _ (.online (.next c r p)) ((grows_next c r p).map _))
  | .online .look => exact slow _ (plain _ (.online .look) (.map _ fun s => ⟨[], Nat.zero_le _, .refl s⟩))
  | .online (.peek c r) =>
    refine slow _ (plain _ (.online (.peek c r)) (.map _ fun s => ?_))
    simp only [around, State.answer]
    split
    exacts [.map _ (.of_forall (fun _ => ⟨[], Nat.zero_le _, .refl s⟩) _), Grows.pure _ s]
end MoulinHelped.Adaptive.Stored
