import MoulinMajority.Adaptive.Counted.Proof.BankPatch
/-! # What a move adds to the state after the commit point -/
noncomputable section
namespace MoulinMajority.Adaptive.Stored
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {α β : Type} {s s' s'' : State G} {l l' : List (Party G)} {k k' : ℕ}

theorem leaves_any {Q : Type} {R : Q → Type} (p : Prog Q R α) : Leaves (fun _ => True) p := .of_forall (fun _ => trivial) p
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (g : (x : Q) → Prog Q' R' (R x))
    (h : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact (leaves_any _).bind fun y _ => ih y (h y)
theorem _root_.MoulinMajority.Adaptive.Sure.leaves {Q : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Sure P p) : Leaves P p := by
  obtain ⟨y, rfl⟩ := h
  exact .map _ (.of_forall (·.2) y)

/-- s' has the runs of s and new runs at the parties l, all shares of s, and at most k tags more. -/
def Grown (s s' : State G) (l : List (Party G)) (k : ℕ) : Prop := s'.runs.map (·.party) = s.runs.map (·.party) ++ l ∧
  s.stored <:+ s'.stored ∧ s'.tags.length ≤ s.tags.length + k
theorem Grown.refl (s : State G) : Grown s s [] k := ⟨(List.append_nil _).symm, List.suffix_refl _, Nat.le_add_right ..⟩
theorem Grown.trans (h : Grown s s' l 0) (h' : Grown s' s'' [] k) : Grown s s'' l k :=
  ⟨by rw [h'.1, h.1, List.append_nil], h.2.1.trans h'.2.1, h'.2.2.trans (Nat.add_le_add_right h.2.2 _)⟩
theorem Grown.of (h : Grown s' s'' [] k) (e : s'.runs.map (·.party) = s.runs.map (·.party) ++ l) (e' : s'.stored = s.stored)
    (e'' : s'.tags = s.tags) : Grown s s'' l k := Grown.trans ⟨e, e' ▸ List.suffix_refl _, (congrArg _ e'').le⟩ h
theorem map_set {γ : Type} {f : α → γ} {u : List α} {c : ℕ} {a b : α} (h : u[c]? = some a) (e : f b = f a) : (u.set c b).map f = u.map f := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.map_set, e, ← List.getElem_map f (h := by simpa using lt), List.set_getElem_self]
variable [Bad]
theorem grown_serve (a : OnlineRun G) (x : Ask) : Leaves (fun r => Grown s r.2 [] 0) (s.serve a x) := by
  cases x with
  | store key y => exact ⟨(List.append_nil _).symm, List.suffix_cons .., le_rfl⟩
  | report key => exact .refl s
  | _ => exact .map _ (.of_forall (fun _ => by exact .refl s) _)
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
    refine ⟨?_, List.suffix_refl _, le_rfl⟩
    rw [List.map_map, List.append_nil]; exact List.map_congr_left fun b _ => by dsimp only [comp]; split_ifs <;> rfl
theorem grown_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    Leaves (fun r => Grown s r.2 [] 1) (State.settle hooks c p s) := by
  induction p generalizing s with
  | done b =>
    refine ⟨List.ext_getElem? fun i => ?_, List.suffix_refl _, Nat.le_succ _⟩
    simp only [List.append_nil, List.getElem?_map, List.getElem?_modify]
    cases s.runs[i]? <;> simp only [Option.map_none, Option.map_some, Functor.map]
    split <;> rfl
  | fail => exact .refl s
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact .refl s
    | some a =>
      refine (grown_ahead a f.step).bind fun s' h => h.trans ⟨?_, List.suffix_refl _, ?_⟩
      · rw [List.append_nil]
        cases hb : s'.runs[c]? with
        | none => exact congrArg _ (List.set_eq_of_length_le (List.getElem?_eq_none_iff.1 hb))
        | some b => exact map_set hb rfl
      · dsimp only [Run.send]; split_ifs; exacts [le_rfl, Nat.le_succ _]
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact .refl s
    | some a => exact (leaves_via _ (leaves_via _ (grown_serve a x))).bind fun r h => (ih _ _).mono fun _ g => h.trans g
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
    ⟨[e.party], le_rfl, h.of (by simp) rfl rfl⟩
theorem grows_open (c ts msg) (s : State G) :
    Leaves (fun r => r.1.2.length ≤ 1 ∧ ∃ l, l.length ≤ 1 ∧ Grown s r.2 l 1) (State.open hooks c ts msg s) := by
  have same : Leaves (fun r => r.1.2.length ≤ 1 ∧ ∃ l, l.length ≤ 1 ∧ Grown s r.2 l 1)
    (pure ((.quiet, []), s) : Over G ((Response G × List (Party G × Task G × ℕ)) × State G)) := ⟨Nat.zero_le _, [], Nat.zero_le _, .refl s⟩
  unfold State.open
  split
  swap; · exact same
  rename_i a ha
  split
  swap; · exact same
  split_ifs
  swap; · exact same
  exact .map _ ((grown_settle ..).mono fun _ h => ⟨le_rfl, [a.party], le_rfl,
    h.of (by rw [List.map_append, map_set ha (by rfl)]; rfl) rfl rfl⟩)
theorem grows_next (c r p) : Grows (State.answer (G := G) hooks (.next c r p)) := fun s => by
  simp only [State.answer]
  split
  swap; · exact Grows.pure _ s
  rename_i a ha
  split
  swap; · exact Grows.pure _ s
  rename_i y _
  have h : Grown s { s with runs := s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } } [] 0 :=
    ⟨by rw [List.append_nil]; exact map_set ha rfl, List.suffix_refl _, le_rfl⟩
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
omit [Bad] in
/-- A move adds one run after the commit point, one tag and one opening at most, and keeps all shares. -/
theorem grows_move (x : Move G) (z : Stand G) : Leaves (fun y => y.2.opened.length ≤ z.opened.length + 1 ∧ ∃ l, l.length ≤ 1 ∧ Grown z.s y.2.s l 1)
    (answer (.move x) z) := by
  let _ := Bad.of z.fallen
  have plain (I) (x : Move G) (h : Grows (Adaptive.answer Task.plan (around I) x z.w)) : Leaves (fun y : x.Reply × Stand G =>
      y.2.opened.length ≤ z.opened.length + 1 ∧ ∃ l, l.length ≤ 1 ∧ Grown z.s y.2.s l 1)
      ((fun r => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> host (around I) x (z.w, z.s)) :=
    .map _ (.map _ ((h z.s).mono fun _ g => ⟨Nat.le_succ _, g⟩))
  match x with
  | .start j t =>
    refine .map _ (Leaves.mono (P := fun r => ∃ l, l.length ≤ 1 ∧ Grown z.s r.2 l 1) ?_ fun _ g => ⟨Nat.le_succ _, g⟩)
    rw [begin_eq]; exact ⟨[], Nat.zero_le _, .refl _⟩
  | .online (.sign c ts msg) =>
    exact .map _ ((grows_open c ts msg z.s).mono fun _ g => ⟨by rw [List.length_append]; exact Nat.add_le_add_left g.1 _, g.2⟩)
  | .reply c r p => exact plain _ (.reply c r (z.names c p)) (grows_reply _ _ _ _ _)
  | .abort c => exact plain _ (.abort c) (by rw [answer_stop]; exact .pure _)
  | .look => exact plain _ .look (.pure _)
  | .online (.ora y) => exact plain _ (.online (.ora y)) (.map _ fun s => .map _ (.of_forall (fun _ => ⟨[], Nat.zero_le _, .refl s⟩) _))
  | .online (.next c r p) => exact plain _ (.online (.next c r p)) ((grows_next c r p).map _)
  | .online .look => exact plain _ (.online .look) (.map _ fun s => ⟨[], Nat.zero_le _, .refl s⟩)
end MoulinMajority.Adaptive.Stored
