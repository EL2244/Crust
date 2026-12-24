import Refine.MoulinHelped.Join.Eval
import Shared.Games.Base.Mean
open MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped.Frame
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β Q σ : Type} {R : Q → Type}

inductive Alw (P : α → Prop) : Prog Q R α → Prop
  | ret {a} : P a → Alw P (.ret a)
  | draw {γ : Type} {p : PMF γ} {k} : (∀ x, Alw P (k x)) → Alw P (.draw p k)
  | ask {q k} : (∀ r, Alw P (k r)) → Alw P (.ask q k)
theorem Alw.any (p : Prog Q R α) : Alw (fun _ => True) p := by
  induction p with
  | ret a => exact .ret trivial
  | draw p k ih => exact .draw ih
  | ask q k ih => exact .ask ih
theorem Alw.pure {P : α → Prop} {a : α} (h : P a) : Alw P (Pure.pure a : Prog Q R α) := .ret h
theorem Alw.bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} (h : Alw P p) {f : α → Prog Q R β}
    (hf : ∀ a, P a → Alw P' (f a)) : Alw P' (p >>= f) := by
  induction h with
  | ret h => exact hf _ h
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
theorem Alw.mono {P P' : α → Prop} {p : Prog Q R α} (h : Alw P p) (e : ∀ a, P a → P' a) : Alw P' p := by
  induction h with
  | ret h => exact .ret (e _ h)
  | draw _ ih => exact .draw ih
  | ask _ ih => exact .ask ih
theorem Alw.map {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} (h : Alw P p) {f : α → β} (hf : ∀ a, P a → P' (f a)) :
    Alw P' (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun a x => .pure (hf a x)
theorem Alw.all {P' : β → Prop} (p : Prog Q R α) {f : α → β} (hf : ∀ a, P' (f a)) : Alw P' (f <$> p) :=
  (Alw.any p).map fun a _ => hf a
theorem Alw.runC {P : α → Prop} {p : Prog Q R α} (h : Alw P p) (ch : Pick) (ans) (s : σ) (f : Feed) : P (Helped.runC ch ans p s f).1 := by
  induction h generalizing s f with
  | ret h => exact h
  | draw _ ih => exact ih _ _ _
  | ask _ ih => exact ih _ _ _
theorem Alw.runP {P : α → Prop} {p : Prog Q R α} (h : Alw P p) (ch : Pick) (ans) (s : σ) (f : Feed) : P (Helped.runP ch ans p s f).1 := by
  induction h generalizing s f with
  | ret h => exact h
  | draw _ ih => unfold Helped.runP; split; split; all_goals exact ih _ _ _
  | ask _ ih => exact ih _ _ _

def Holds (t : ℕ → Prop) (l l' : List α) : Prop := l.length ≤ l'.length ∧ ∀ e, ¬ t e → e < l.length → l'[e]? = l[e]?
theorem Holds.refl (t) (l : List α) : Holds t l l := ⟨le_rfl, fun _ _ _ => rfl⟩
theorem Holds.trans {t} {a b c : List α} (h : Holds t a b) (h' : Holds t b c) : Holds t a c :=
  ⟨h.1.trans h'.1, fun e x y => (h'.2 e x (y.trans_le h.1)).trans (h.2 e x y)⟩
theorem Holds.set (l : List α) (c : ℕ) (a : α) : Holds (· = c) l (l.set c a) :=
  ⟨by simp, fun _ x _ => List.getElem?_set_ne (Ne.symm x)⟩
theorem Holds.snoc (t) (l : List α) (a : α) : Holds t l (l ++ [a]) := ⟨by simp, fun _ _ y => List.getElem?_append_left y⟩
theorem Holds.past {t} {l m : List α} {a : α} (h : Holds (· = l.length) (l ++ [a]) m) : Holds t l m ∧ l.length < m.length :=
  have e : l.length + 1 ≤ m.length := by simpa using h.1
  ⟨⟨by omega, fun _ _ y => (h.2 _ y.ne (by simp; omega)).trans (List.getElem?_append_left y)⟩, e⟩

theorem serve_runs (s : State G) (a : OnlineRun G) (x : Ask) : Alw (·.2.runs = s.runs) (s.serve a x) := by
  cases x <;> first | exact .all _ fun _ => rfl | exact .pure rfl
variable (v : Bool → Box.X Vals)
theorem settle_late (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    Alw (fun r => Holds (· = c) s.runs r.2.runs) (State.settle { realHooks with wideMask := v } c p s) := by
  induction p generalizing s with
  | done b => exact .pure ⟨by simp, fun e x _ => by simp [Ne.symm x]⟩
  | fail => exact .pure (.refl ..)
  | ask x k ih =>
    unfold State.settle
    rcases s.runs[c]? with _ | a
    · exact .pure (.refl ..)
    · exact (serve_runs s a x).bind fun y e => e ▸ ih y.1 y.2
  | send f k ih =>
    unfold State.settle
    rcases s.runs[c]? with _ | a
    · exact .pure (.refl ..)
    · exact .pure (.set ..)
theorem enter_late (e : Entry G) (s : State G) :
    Alw (fun r => Holds (fun _ => False) s.runs r.2.runs) (State.enter { realHooks with wideMask := v } e s) := by
  unfold State.enter
  dsimp only
  split <;> exact (Alw.any _).bind fun _ _ => (settle_late v _ _ _).mono fun _ h => h.past.1
theorem settle_early (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : State G) :
    Alw (fun r => Holds (· = c) w.runs r.1.2.runs ∧ Holds (fun _ => False) s.runs r.2.runs)
      ((w.settle (mode { realHooks with wideMask := v } fun _ _ _ => pure 0) c a p).run s) := by
  cases p with
  | done κ =>
    unfold World.settle World.commit
    dsimp only
    rcases a.transcript.sid with _ | I
    · exact .pure ⟨.set .., .refl ..⟩
    · simp only [Option.elim]
      split <;> rw [StateT.run_bind] <;>
        refine Alw.bind (P := fun r : World G × State G => r.1.runs = w.runs.set c { a with result := κ } ∧ r.2 = s)
          (.pure ⟨rfl, rfl⟩) fun r h => ?_
      all_goals
        rw [StateT.run_map]
        exact (enter_late v _ _).map fun _ x => ⟨h.1 ▸ .set .., h.2 ▸ x⟩
  | _ => exact .pure ⟨.set .., .refl ..⟩

def Core (a : Option (ℕ ⊕ ℕ)) (z z' : GameState G) : Prop :=
  Holds (fun e => a = some (.inl e)) z.1.runs z'.1.runs ∧ Holds (fun e => a = some (.inr e)) z.2.runs z'.2.runs
theorem Core.refl (a) (z : GameState G) : Core a z z := ⟨.refl .., .refl ..⟩
theorem Holds.weaken {t t' : ℕ → Prop} {l l' : List α} (h : Holds t l l') (e : ∀ x, t x → t' x) : Holds t' l l' :=
  ⟨h.1, fun x y => h.2 x fun z => y (e x z)⟩
theorem core_reply (e r p d u) (z : GameState G) : Alw (fun y => Core (some (.inl e)) z y.2) ((StepCall.reply e r p d u).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer]
  split
  · split
    · exact (settle_early (fun _ => pure u) w e _ _ s).map fun _ h => ⟨h.1.weaken fun _ x => x ▸ rfl, h.2.weaken nofun⟩
    · exact .pure ⟨(Holds.set ..).weaken fun _ x => x ▸ rfl, .refl ..⟩
  · exact .pure (.refl ..)
theorem core_next (e r p) (z : GameState G) : Alw (fun y => Core (some (.inr e)) z y.2) ((StepCall.next e r p).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer]
  split
  · split
    · next y _ =>
      refine Alw.map (P := fun y => Holds (· = e) s.runs y.2.runs) ?_ fun _ h => ⟨.refl .., h.weaken fun _ x => x ▸ rfl⟩
      cases y
      · exact .pure (.set ..)
      · exact (settle_late _ e _ _).mono fun _ h => (Holds.set ..).trans h
    · exact .pure (.refl ..)
  · exact .pure (.refl ..)
theorem brief_late (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    Alw (fun r => Holds (· = c) s.runs r.2.runs) (State.fastSettle bared c x p s) := by
  induction p generalizing s with
  | done b => exact .pure (.refl ..)
  | fail => exact .pure (.refl ..)
  | ask z k ih =>
    unfold State.fastSettle
    rcases s.runs[c]? with _ | a
    · exact .pure (.refl ..)
    · exact (serve_runs s a z).bind fun y e => e ▸ ih y.1 y.2
  | send f k ih =>
    unfold State.fastSettle
    rcases s.runs[c]? with _ | a
    · exact .pure (.refl ..)
    · refine Alw.map (P := fun r => r.2.runs = s.runs) (.pure ?_) fun r h => h ▸ .set ..
      split <;> rfl
theorem core_onward (e r x) (z : GameState G) : Alw (fun y => Core (some (.inr e)) z y.2) ((StepCall.fastNext e r x).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer, State.answer]
  refine Alw.map (P := fun y => Holds (· = e) s.runs y.2.runs) ?_ fun _ h => ⟨.refl .., h.weaken fun _ x => x ▸ rfl⟩
  split
  · exact (brief_late e _ _ _).mono fun _ h => (Holds.set ..).trans h
  · exact .pure (.refl ..)
theorem core_brief (e ts m x) (z : GameState G) :
    Alw (fun y => Core (some (.inr e)) z y.2 ∧ ∀ b, y.1 = .sent b → z.2.runs.length < y.2.2.runs.length) ((StepCall.fastSign e ts m x).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer, State.answer]
  refine Alw.map (P := fun r => Holds (· = e) s.runs r.2.runs ∧ ∀ b, r.1 = .sent b → s.runs.length < r.2.runs.length) ?_
    fun _ h => ⟨⟨.refl .., h.1.weaken fun _ x => x ▸ rfl⟩, h.2⟩
  split
  · split
    · next a _ _ _ _ =>
      generalize s.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) = met
      split
      · refine (brief_late _ _ _ _).mono fun _ h => ?_
        rw [← List.length_set (i := e)] at h
        exact ⟨(Holds.set ..).trans h.past.1, fun _ _ => by simpa using (h.past (t := fun _ => True)).2⟩
      · exact .pure ⟨.refl .., nofun⟩
    · exact .pure ⟨.refl .., nofun⟩
  · exact .pure ⟨.refl .., nofun⟩
theorem core_start (a j t) (z : GameState G) : Alw (fun y => Core a z y.2 ∧ ∀ b, y.1 = .sent b → z.1.runs.length < y.2.1.runs.length)
    ((StepCall.move (.start j t)).answer z) := by
  simp only [StepCall.answer, host, answer, StateT.run_bind]
  refine Alw.map (P := fun r => Core a z (r.1.2, r.2) ∧ ∀ b, r.1.1 = .sent b → z.1.runs.length < r.1.2.runs.length) ?_ fun _ h => h
  refine Alw.bind (P := fun r => r.2 = z.2) (.pure rfl) fun r h => ?_
  split
  · exact (settle_early _ _ _ _ _ _).mono fun _ x => ⟨⟨x.1.past.1, h ▸ x.2.weaken nofun⟩, fun _ _ => (x.1.past (t := fun _ => True)).2⟩
  · exact .pure ⟨h ▸ .refl .., nofun⟩
theorem core_online (e ts m) (z : GameState G) :
    Alw (fun y => Core (some (.inr e)) z y.2 ∧ ∀ b, y.1 = .sent b → z.2.runs.length < y.2.2.runs.length)
      ((StepCall.move (.online (.sign e ts m))).answer z) := by
  simp only [StepCall.answer, host, answer, StateT.run_map]
  refine Alw.map (P := fun r => Core (some (.inr e)) z (r.1.2, r.2) ∧ ∀ b, r.1.1 = .sent b → z.2.runs.length < r.2.runs.length) ?_
    fun _ h => h
  refine Alw.map (P := fun r => Holds (· = e) z.2.runs r.2.runs ∧ ∀ b, r.1 = .sent b → z.2.runs.length < r.2.runs.length) ?_
    fun _ h => ⟨⟨.refl .., h.1.weaken fun _ x => x ▸ rfl⟩, h.2⟩
  show Alw _ (State.answer realHooks (.sign e ts m) z.2)
  simp only [State.answer]
  split
  · split
    · next a _ _ _ _ =>
      generalize z.2.attemptsSpent + (if a.transcript.task.IsSpender a.party then ts.length else 0) = met
      split
      · refine (settle_late _ _ _ _).mono fun _ h => ?_
        rw [← List.length_set (i := e)] at h
        exact ⟨(Holds.set ..).trans h.past.1, fun _ _ => by simpa using (h.past (t := fun _ => True)).2⟩
      · exact .pure ⟨.refl .., nofun⟩
    · exact .pure ⟨.refl .., nofun⟩
  · exact .pure ⟨.refl .., nofun⟩

def Grown (s s' : Safe G) : Prop := s.kems <+: s'.kems ∧ s.pairs <+: s'.pairs ∧ s.names <+: s'.names
theorem Grown.refl (s : Safe G) : Grown s s := ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩
theorem Grown.trans {a b c : Safe G} (h : Grown a b) (h' : Grown b c) : Grown a c :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩
theorem safe_source (s : Safe G) : Alw (Grown s) (s.source true) :=
  (Alw.any _).bind fun _ _ => (Alw.any _).bind fun _ _ => .pure (Grown.refl s)
theorem safe_next (s : Safe G) (n : ℕ) : Alw (fun y => Grown s y.2) (s.next true n) := by
  refine Alw.map (P := Grown s) ?_ fun _ h => h
  split
  exacts [safe_source s, .pure (Grown.refl s)]
theorem safe_answer (k : Kit G) (s : Safe G) (x : SecretCall G) : Alw (fun y => Grown s y.2) (s.answer k true x) := by
  cases x with
  | ask | hash => exact .ask fun _ => .ret (Grown.refl s)
  | hedge | disclose => exact .pure (Grown.refl s)
  | source => exact (safe_source s).map fun _ h => h
  | nonce => exact safe_next s _
  | seed => exact (safe_next s _).map fun _ h => h.trans ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_append ..⟩
  | enc h =>
    refine (safe_next s _).bind fun _ g => (Alw.any _).bind fun y _ => ?_
    cases y
    · exact .pure g
    · exact .pure (g.trans ⟨List.prefix_append .., List.prefix_rfl, List.prefix_rfl⟩)
  | pair =>
    refine (Alw.any _).bind fun _ _ => (Alw.any _).bind fun _ _ => (Alw.any _).bind fun _ _ => Alw.pure ?_
    exact ⟨List.prefix_rfl, List.prefix_append .., List.prefix_rfl⟩
  | outside => exact (Alw.any _).bind fun _ _ => .all _ fun _ => Grown.refl s
  | run => exact .all _ fun _ => ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_append ..⟩
  | draws n x =>
    simp only [Safe.answer]
    cases x.input
    · exact .pure (Grown.refl s)
    · exact .all _ fun _ => Grown.refl s
  | wideMask => exact (safe_source s).bind fun _ g => (safe_next _ _).bind fun _ h => .all _ fun _ => g.trans h
  | refused n x =>
    rcases x with x | ⟨y, h⟩
    · simp only [Safe.answer]
      cases x.input
      · exact .pure (Grown.refl s)
      · exact (Alw.any _).map fun _ _ => Grown.refl s
    · simp only [Safe.answer]
      exact (Alw.any _).map fun _ _ => Grown.refl s
  | _ => exact .all _ fun _ => Grown.refl s
end Refine.Helped.Frame
