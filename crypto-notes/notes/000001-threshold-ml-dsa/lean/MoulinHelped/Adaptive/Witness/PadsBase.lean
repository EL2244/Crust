import MoulinHelped.Adaptive.Witness.Falls
/-! # What the steps of six rounds keep -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness.Pads
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β γ : Type} {F : Finset (Party G)}

/-- The party and the task of a run. -/
def top (a : OnlineRun G) : Party G × Task G := (a.party, a.transcript.task)
/-- Each run that waits for nothing keeps its party and its points, and goes on waiting for nothing. -/
def Idle (l l' : List (OnlineRun G)) : Prop := ∀ (c : ℕ) (a : OnlineRun G), l[c]? = some a → a.wait = none → ∃ b : OnlineRun G, l'[c]? = some b ∧ b.party = a.party ∧ b.own = a.own ∧ b.wait = none
theorem Idle.refl (l : List (OnlineRun G)) : Idle l l := fun _ a h u => ⟨a, h, rfl, rfl, u⟩
theorem Idle.trans {l l' l'' : List (OnlineRun G)} (h : Idle l l') (h' : Idle l' l'') : Idle l l'' := fun c a e u =>
  let ⟨b, e', p, o, v⟩ := h c a e u; let ⟨b', e'', p', o', v'⟩ := h' c b e' v; ⟨b', e'', p'.trans p, o'.trans o, v'⟩
/-- Each run keeps its number, party and task, idle runs keep their points, and the runs of the parties of F do not change. -/
structure Keeps (F : Finset (Party G)) (l l' : List (OnlineRun G)) : Prop where
  tops : l.map top <+: l'.map top
  idle : Idle l l'
  old : ∀ a ∈ l', a.party ∈ F → a ∈ l
theorem Keeps.refl (l : List (OnlineRun G)) : Keeps F l l := ⟨List.prefix_rfl, .refl _, fun _ h _ => h⟩
theorem Keeps.trans {l l' l'' : List (OnlineRun G)} (h : Keeps F l l') (h' : Keeps F l' l'') : Keeps F l l'' :=
  ⟨h.tops.trans h'.tops, h.idle.trans h'.idle, fun a m u => h.old a (h'.old a m u) u⟩
theorem Keeps.put {l₀ l : List (OnlineRun G)} (k : Keeps F l₀ l) {c : ℕ} {a b : OnlineRun G} (h : l[c]? = some a) (e : top b = top a) (ha : a.party ∉ F)
    (hi : ∀ a₀ : OnlineRun G, l₀[c]? = some a₀ → a₀.wait = none → a.wait = none → b.own = a.own ∧ b.wait = none) : Keeps F l₀ (l.set c b) := by
  obtain ⟨lt, q⟩ := List.getElem?_eq_some_iff.1 h
  refine ⟨?_, fun n a₀ e₀ u => ?_, fun y m u => k.old y ((List.mem_or_eq_of_mem_set m).resolve_right ?_) u⟩
  · have : (l.map top)[c]'(by simpa using lt) = top a := by simp [q]
    rw [List.map_set, e, ← this, List.set_getElem_self]; exact k.tops
  · obtain ⟨y, ey, p, o, v⟩ := k.idle n a₀ e₀ u
    by_cases hn : c = n
    · subst hn
      obtain rfl : y = a := Option.some.inj (ey.symm.trans h)
      exact ⟨b, List.getElem?_set_self lt, (congrArg Prod.fst e).trans p, (hi a₀ e₀ u v).1.trans o, (hi a₀ e₀ u v).2⟩
    · exact ⟨y, (List.getElem?_set_ne hn).trans ey, p, o, v⟩
  · rintro rfl
    exact ha ((show y.party = a.party from congrArg Prod.fst e) ▸ u)
theorem Keeps.set {l : List (OnlineRun G)} {c : ℕ} {a b : OnlineRun G} (h : l[c]? = some a) (e : top b = top a) (ha : a.party ∉ F)
    (hi : a.wait = none → b.own = a.own ∧ b.wait = none := by first | exact fun u => ⟨rfl, u⟩ | exact fun _ => ⟨rfl, rfl⟩) : Keeps F l (l.set c b) :=
  (Keeps.refl l).put h e ha fun _ _ _ => hi
theorem Keeps.add (l : List (OnlineRun G)) {a} (ha : a.party ∉ F) : Keeps F l (l ++ [a]) :=
  ⟨by rw [List.map_append]; exact List.prefix_append _ _,
    fun _ b e u => ⟨b, (List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1).trans e, rfl, rfl, u⟩,
    fun y m u => (List.mem_append.1 m).resolve_right fun e => ha (List.mem_singleton.1 e ▸ u)⟩
theorem top_at {l l' : List (OnlineRun G)} (h : l.map top <+: l'.map top) {c : ℕ} {a} (ha : l[c]? = some a) : ∃ b, l'[c]? = some b ∧ top b = top a := by
  obtain ⟨u, e⟩ := h
  have : (l'.map top)[c]? = some (top a) := by
    rw [← e, List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 ha).1), List.getElem?_map, ha]; rfl
  rw [List.getElem?_map] at this
  exact Option.map_eq_some_iff.1 this
/-- A step that also keeps the state of four-round sessions. -/
def Step (F : Finset (Party G)) (s s' : State G) : Prop := Keeps F s.runs s'.runs ∧ s'.fast = s.fast
theorem Step.refl (s : State G) : Step F s s := ⟨.refl _, rfl⟩
theorem Step.trans {s s' s'' : State G} (h : Step F s s') (h' : Step F s' s'') : Step F s s'' := ⟨h.1.trans h'.1, h'.2.trans h.2⟩
theorem serve_same (s : State G) (a : OnlineRun G) (x : Ask) : Leaves (fun r => r.2.runs = s.runs ∧ r.2.fast = s.fast) (s.serve a x) := by
  cases x with
  | store key sh => exact ⟨rfl, rfl⟩
  | report key => exact ⟨rfl, rfl⟩
  | _ => simp only [State.serve]; exact leaves_map (fun _ _ => ⟨rfl, rfl⟩) (leaves_any _)
theorem take_waits {H O Q β : Type} {R : Q → Type} [Bad] {a : Run G H O Q R β} {tags x r p y} (h : a.take tags x r p = some y) : a.wait ≠ none := fun e => by
  simp [Run.take, e] at h
variable [Bad]
theorem step_settle {s₀ : State G} (c : ℕ) (h₀ : ∀ a ∈ s₀.runs[c]?, a.wait ≠ none) (p : PostCommit G (Option ReadyBatch)) (s : State G) (k₀ : Step F s₀ s)
    (h : ∀ a ∈ s.runs[c]?, a.party ∉ F) : Leaves (fun r => Step F s₀ r.2) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done b =>
    refine ⟨?_, k₀.2⟩
    show Keeps F s₀.runs (s.runs.modify c _)
    rw [List.modify_eq_set_getElem?]
    cases ha : s.runs[c]? with
    | none => exact k₀.1
    | some a => exact k₀.1.put ha rfl (h a ha) fun a₀ e u => absurd u (h₀ a₀ e)
  | fail => exact k₀
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact k₀
    | some a => exact ⟨k₀.1.put ha (by simp only [ha, Option.getD_some]; rfl) (h a ha) fun a₀ e u => absurd u (h₀ a₀ e), k₀.2⟩
  | ask x k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact k₀
    | some a => exact leaves_bind (fun r u => ih _ _ (k₀.trans ⟨u.1 ▸ .refl _, u.2⟩) (by rw [u.1]; exact h)) (serve_same s a x)
theorem step_from {s : State G} {l} (k : Keeps F s.runs l) (c p) (h : ∀ a ∈ l[c]?, a.party ∉ F) (h₀ : ∀ a ∈ s.runs[c]?, a.wait ≠ none := by simp) :
    Leaves (fun r => Step F s r.2) (State.settle realHooks c p { s with runs := l }) := step_settle c h₀ p _ ⟨k, rfl⟩ h
omit [Bad] in
theorem last_run {l : List (OnlineRun G)} {n a} (e : n = l.length) (ha : a.party ∉ F) : ∀ b ∈ (l ++ [a])[n]?, b.party ∉ F := by
  subst e; simpa using ha
/-- Code on the state after the commit point makes such steps, and its result meets Q. -/
def Goes (F : Finset (Party G)) (p : State G → X (β × State G)) (Q : β → Prop) : Prop := ∀ s, Leaves (fun r => Q r.1 ∧ Step F s r.2) (p s)
omit [Bad] in
theorem Goes.pure {a : β} {Q : β → Prop} (h : Q a) : Goes F (pure a : StateT (State G) X β) Q := fun _ => ⟨h, .refl _⟩
omit [Bad] in
theorem Goes.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {P Q} (hp : Goes F p P) (hf : ∀ b, P b → Goes F (f b) Q) : Goes F (p >>= f) Q :=
  fun s => leaves_bind (fun _ h => leaves_mono (fun _ v => ⟨v.1, h.2.trans v.2⟩) (hf _ h.1 _)) (hp s)
omit [Bad] in
theorem Goes.map {p : StateT (State G) X β} {f : β → γ} {P} {Q : γ → Prop} (hp : Goes F p P) (h : ∀ b, P b → Q (f b)) : Goes F (f <$> p) Q := by
  rw [map_eq_pure_bind]; exact hp.bind fun b u => .pure (h b u)
theorem goes_enter (e : Entry G) (he : e.party ∉ F) : Goes F (State.enter realHooks e) fun _ => True := fun s => by
  simp only [State.enter]
  split <;> exact leaves_bind (fun _ _ => leaves_mono (fun _ v => ⟨trivial, v⟩)
    (step_from (.add _ (by exact he)) _ _ (last_run rfl (by exact he)))) (leaves_any _)
/-- The mode of the game. -/
abbrev real : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
/-- The runs of the parties of F wait for nothing before the commit point. -/
def Mute (F : Finset (Party G)) (w : World G) : Prop := ∀ a ∈ w.runs, a.party ∈ F → a.wait = none
omit [Bad] in
theorem Mute.set {w : World G} (h : Mute F w) {c b} (hb : b.party ∈ F → b.wait = none) : ∀ a ∈ w.runs.set c b, a.party ∈ F → a.wait = none :=
  fun a m => (List.mem_or_eq_of_mem_set m).elim (h a) fun e => e ▸ hb
theorem goes_commit (w : World G) (a : PrepRun G) (κ) (ha : a.party ∉ F) : Goes F (World.commit w real a κ) fun r => r.2.runs = w.runs := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact .pure rfl
  | some I =>
    simp only [Option.elim]
    split
    · exact .bind (P := (·.runs = w.runs)) (.pure rfl) fun w h => .map (goes_enter _ ha) fun _ _ => h
    · exact .bind (P := (·.runs = w.runs)) (.map (P := fun _ => True) (fun _ => ⟨trivial, .refl _⟩) fun _ _ => rfl) fun w h => .map (goes_enter _ ha) fun _ _ => h
theorem goes_pre (w : World G) (hw : Mute F w) (c) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (ha : a.party ∉ F) :
    Goes F (World.settle w real c a p) fun r => Mute F r.2 := by
  cases p with
  | send s k => exact .pure (hw.set fun u => absurd u ha)
  | done κ => exact fun s => leaves_mono (fun r h => ⟨fun b m => hw.set (b := { a with result := some κ }) (fun u => absurd u ha) b ((show r.1.2.runs = _ from h.1) ▸ m), h.2⟩) (goes_commit _ _ _ (by exact ha) s)
  | fail => exact .pure (hw.set fun u => absurd u ha)
  | ask x k => exact x.elim
theorem goes_reply (w : World G) (hw : Mute F w) (c r p) : Goes F (answer Task.plan real (.reply c r p) w) fun y => Mute F y.2 := by
  simp only [answer]
  split
  · rename_i a ha
    split
    · rename_i y hy
      have h : a.party ∉ F := fun u => take_waits hy (hw a (List.mem_of_getElem? ha) u)
      have tab (w' : World G) : Goes F ((real (G := G)).table w') fun _ => True := fun s => leaves_map (fun _ _ => ⟨trivial, .refl _⟩) (leaves_any _)
      have dith (w' : World G) (b) : Goes F ((real (G := G)).dither w' b) fun _ => True := fun s => leaves_map (fun _ _ => ⟨trivial, .refl _⟩) (leaves_any _)
      repeat' split
      all_goals first | exact .pure (hw.set fun _ => rfl) | skip
      all_goals
        refine .bind (P := fun w' : World G => Mute F w') (by first | exact .pure hw | exact .map (tab _) fun _ _ => hw) fun w' hw' => ?_
        exact .bind (P := fun _ => True) (by first | exact .pure trivial | exact dith _ _) fun _ _ => goes_pre w' hw' _ _ _ h
    · exact .pure hw
  · exact .pure hw
theorem goes_begin (w : World G) (hw : Mute G.corrupt w) (j t) : Goes G.corrupt (begin real j t w) fun y => Mute G.corrupt y.2 := by
  simp only [begin]
  refine .bind (P := fun _ => True) (fun _ => ⟨trivial, .refl _⟩) fun b _ => ?_
  split
  · rename_i h
    exact goes_pre _ (fun a m => (List.mem_append.1 m).elim (hw a) fun e _ => List.mem_singleton.1 e ▸ rfl) _ _ _ (mem_sdiff.1 h.2.1).2
  · exact .pure hw
/-- The runs of the parties of F wait for nothing and have no result after the commit point. -/
def Ended (F : Finset (Party G)) (s : State G) : Prop := ∀ a ∈ s.runs, a.party ∈ F → a.wait = none ∧ a.result = none
theorem step_next (c r p) (s : State G) (hs : Ended F s) : Leaves (fun y => Step F s y.2) (State.answer realHooks (.next c r p) s) := by
  simp only [State.answer]
  split
  · rename_i a ha
    split
    · rename_i y hy
      have h : a.party ∉ F := fun u => take_waits hy (hs a (List.mem_of_getElem? ha) u).1
      cases y with
      | inl y => exact ⟨.set ha rfl h, rfl⟩
      | inr y =>
        refine step_from (.set ha (by rfl) h) _ _ (fun b hb => ?_) fun b hb => Option.some.inj (ha.symm.trans hb) ▸ take_waits hy
        rw [Option.mem_def, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
        exact Option.some.inj hb ▸ h
    · exact .refl _
  · exact .refl _
theorem step_open (c ts msg) (s : State G) (hs : Ended F s) : Leaves (fun y => Step F s y.2) (State.open realHooks c ts msg s) := by
  simp only [State.open]
  split
  · rename_i a ha
    split
    · rename_i pool hp
      have h : a.party ∉ F := fun u => by rw [(hs a (List.mem_of_getElem? ha) u).2] at hp; cases hp
      split
      · refine leaves_map (P := fun y : Response G × State G => Step F s y.2) (fun _ v => by exact v) (step_from ?_ _ _ ?_)
        · refine Keeps.trans ?_ (.add _ h)
          exact .set ha rfl h
        · exact last_run (List.length_set ..).symm h
      · exact .refl _
    · exact .refl _
  · exact .refl _
theorem peek_same (c r) (s : State G) : Leaves (fun y => y.2 = s) (State.answer realHooks (.peek c r) s) := by
  simp only [State.answer]
  split
  · exact leaves_map (fun _ _ => by rfl) (leaves_any _)
  · rfl
end MoulinHelped.Adaptive.Witness.Pads
