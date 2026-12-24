import Refine.MoulinHelped.Join.Eval
import Refine.MoulinHelped.Join.LinkedBase
import Refine.MoulinHelped.Proof.Short.Flow
import Shared.Games.Base.Mean
open Moulin.Proof.Box MoulinMajority MoulinHelped
noncomputable section
namespace Refine.Helped.Cored
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} {Q : Type} {R : Q → Type} {σ : Type}

theorem runC_keeps (ch : Pick) {ans : (q : Q) → σ → Feed → R q × σ × Feed} {I : σ → Prop}
    (h : ∀ q s f, I s → I (ans q s f).2.1) (p : Prog Q R α) : ∀ s f, I s → I (runC ch ans p s f).2.1 := by
  induction p with
  | ret a => exact fun _ _ a => a
  | ask q k ih => exact fun s f a => ih _ _ _ (h q s f a)
  | draw p k ih => exact fun s f a => ih _ _ _ a
inductive All (V : α → Prop) : Prog Q R α → Prop
  | ret {a} : V a → All V (.ret a)
  | ask {q k} : (∀ y, All V (k y)) → All V (.ask q k)
  | draw {γ : Type} {p : PMF γ} {k} : (∀ y, All V (k y)) → All V (.draw p k)
theorem All.run {V : α → Prop} {p : Prog Q R α} (h : All V p) (ch : Pick) (ans : (q : Q) → σ → Feed → R q × σ × Feed) :
    ∀ s f, V (runC ch ans p s f).1 := by
  induction h with
  | ret a => exact fun _ _ => a
  | ask _ ih => exact fun _ _ => ih _ _ _
  | draw _ ih => exact fun _ _ => ih _ _ _
theorem All.bind {V : α → Prop} {W : β → Prop} {p : Prog Q R α} (h : All V p) {g : α → Prog Q R β}
    (hg : ∀ a, V a → All W (g a)) : All W (p >>= g) := by
  induction h with
  | ret a => exact hg _ a
  | ask _ ih => exact .ask ih
  | draw _ ih => exact .draw ih
theorem all_true (p : Prog Q R α) : All (fun _ => True) p := by
  induction p with
  | ret a => exact .ret trivial
  | ask q k ih => exact .ask ih
  | draw p k ih => exact .draw ih
theorem All.map {V : α → Prop} {W : β → Prop} {p : Prog Q R α} (h : All V p) {g : α → β} (hg : ∀ a, V a → W (g a)) :
    All W (g <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun a v => .ret (hg a v)

theorem All.mono {V W : α → Prop} {p : Prog Q R α} (h : All V p) (e : ∀ a, V a → W a) : All W p := by
  induction h with
  | ret a => exact .ret (e _ a)
  | ask _ ih => exact .ask ih
  | draw _ ih => exact .draw ih

def More (late : Prop) (s s' : State G) : Prop := ∃ new, s'.stored = new ++ s.stored ∧ (¬ late → new = [])
theorem More.same {late} {s s' : State G} (h : s'.stored = s.stored) : More late s s' := ⟨[], h, fun _ => rfl⟩
theorem More.trans {late} {s s' s'' : State G} (h : More late s s') (h' : More late s' s'') : More late s s'' := by
  obtain ⟨a, e, u⟩ := h; obtain ⟨b, e', v⟩ := h'
  exact ⟨b ++ a, by rw [e', e, List.append_assoc], fun n => by rw [u n, v n]; rfl⟩
def Unstored (late : Prop) : PostCommit G α → Prop
  | .ask x k => (x matches .store .. → late) ∧ ∀ y, Unstored late (k y)
  | _ => True
theorem unstored_true (F : PostCommit G α) : Unstored True F := by
  induction F with
  | ask x k ih => exact ⟨fun _ => trivial, ih⟩
  | _ => trivial
abbrev hooks (w : Bool → X Vals) : Hooks G X := ⟨id, w, fun _ _ => pure, State.padded⟩
theorem settle_more {late} (w) (c : ℕ) (F : PostCommit G (Option ReadyBatch)) (hF : Unstored late F) (s : State G) :
    All (fun y => More late s y.2) (State.settle (hooks w) c F s) := by
  induction F generalizing s with
  | done b => exact .ret (.same rfl)
  | fail => exact .ret (.same rfl)
  | send m k _ => simp only [State.settle]; cases s.runs[c]? <;> exact .ret (.same rfl)
  | ask x k ih =>
    simp only [State.settle]
    rcases s.runs[c]? with _ | a
    · exact .ret (.same rfl)
    refine All.bind (V := fun y => More late s y.2) ?_ fun y v => (ih y.1 (hF.2 _) y.2).mono fun _ => v.trans
    cases x
    case store key share => exact .ret ⟨[_], rfl, fun n => absurd (hF.1 rfl) n⟩
    case report => exact .ret (.same rfl)
    all_goals exact (all_true _).map fun _ _ => .same rfl
theorem enter_more (w) (e : Entry G) (s : State G) : All (fun y => y.2.stored = s.stored) (State.enter (hooks w) e s) := by
  have fin (p : PostCommit G (Option ReadyBatch)) (hp : Unstored False p) (a) :
      All (fun y => y.2.stored = s.stored) (State.settle (hooks w) s.runs.length p { s with runs := s.runs ++ [a] }) :=
    (settle_more w _ p hp _).mono fun _ ⟨_, e, u⟩ => by rw [e, u id]; rfl
  unfold State.enter
  dsimp only
  split
  · rw [bind_map_left]; exact (all_true _).bind fun _ _ => fin _ (by exact trivial) _
  · exact fin _ (by exact trivial) _
  · exact fin _ (by exact trivial) _

def Bare' (w : World G) : Prop := w.tables = [] ∧ ∀ x ∈ w.committed, x.2 = 0
theorem early_settle (v) (w : World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G)) (s : State G) :
    All (fun y => (Bare' w → Bare' y.1.2) ∧ y.2.stored = s.stored)
      ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a F).run s) := by
  cases F
  case done κ =>
    simp only [World.settle, World.commit]
    rcases Transcript.sid _ with _ | I
    · exact .ret ⟨id, rfl⟩
    simp only [Option.elim]
    split
    · exact (enter_more v _ s).map fun _ e => ⟨id, e⟩
    · exact (enter_more v _ s).map fun _ e => ⟨fun h => ⟨h.1, fun x hx =>
        (List.mem_append.1 hx).elim (h.2 x) fun m => List.mem_singleton.1 m ▸ rfl⟩, e⟩
  all_goals exact .ret ⟨id, rfl⟩
/-- What the steps of the short phase with run number c change. Where P holds, they call for picks alone. -/
structure Briefs (P : Prop) (c : ℕ) (s s' : State G) : Prop where
  (tags : s'.tags = s.tags) (met : s'.attemptsSpent = s.attemptsSpent) (recs : More True s s')
  runs : s'.runs = s.runs ∨ ∃ a log, s.runs[c]? = some a ∧ s'.runs = s.runs.set c { a with log := log }
  marks : ∀ m ∈ s'.fast.marks, m ∈ s.fast.marks ∨ ∃ a, s.runs[c]? = some a ∧ m.1 = (a.party, a.transcript)
  picky : P → s'.stored = s.stored ∧ s'.reports = s.reports ∧ s'.sessions = s.sessions ∧ (Waited s → Waited s')
theorem Briefs.refl {P c} (s : State G) : Briefs P c s s := ⟨rfl, rfl, .same rfl, .inl rfl, fun _ => .inl, fun _ => ⟨rfl, rfl, rfl, id⟩⟩
theorem brief_all (c : ℕ) (x : Vals) (F : PostCommit G Unit) (s : State G) : All (fun y => Briefs (Picky F) c s y.2) (State.fastSettle bared c x F s) := by
  induction F generalizing s with
  | done | fail => exact .ret (.refl s)
  | send m k _ =>
    simp only [State.fastSettle]
    rcases e : s.runs[c]? with _ | a
    · exact .ret (.refl s)
    have wt (z : State G) (u : z.fast.waits = (c, k) :: s.fast.waits) (h : Picky (.send m k : PostCommit G Unit)) (v : Waited s) : Waited z := fun y hy =>
      (List.mem_cons.1 (u ▸ hy)).elim (fun q => by subst q; exact h) (v y)
    simp only [Option.elim, bared, State.bare]
    split <;> refine .ret ⟨rfl, rfl, .same rfl, .inr ⟨a, _, e, rfl⟩, fun y hy => ?_, fun h => ⟨rfl, rfl, rfl, wt _ rfl h⟩⟩
    exacts [(List.mem_cons.1 hy).symm.imp_right fun q => ⟨a, e, congrArg Prod.fst q⟩, .inl hy]
  | ask z k ih =>
    simp only [State.fastSettle]
    rcases s.runs[c]? with _ | a
    · exact .ret (.refl s)
    refine All.bind (V := fun y => y.2.tags = s.tags ∧ y.2.attemptsSpent = s.attemptsSpent ∧ y.2.runs = s.runs ∧ y.2.fast = s.fast ∧ More True s y.2 ∧
      (Picky (.ask z k) → y.2 = s)) ?_ fun y ⟨a1, a2, a3, a4, a5, a6⟩ => (ih y.1 y.2).mono fun u g =>
        ⟨g.tags.trans a1, g.met.trans a2, a5.trans g.recs, a3 ▸ g.runs, a3 ▸ a4 ▸ g.marks, fun h => a6 h ▸ g.picky (h.2 _)⟩
    cases z
    case store => exact .ret ⟨rfl, rfl, rfl, rfl, ⟨[_], rfl, fun n => absurd trivial n⟩, fun h => nomatch h.1⟩
    case report => exact .ret ⟨rfl, rfl, rfl, rfl, .same rfl, fun h => nomatch h.1⟩
    all_goals exact (all_true _).map fun _ _ => ⟨rfl, rfl, rfl, rfl, .same rfl, by first | exact fun _ => rfl | exact fun h => nomatch h.1⟩
theorem short_picky (t : MoulinHelped.Task G) (i p ts m) : ∃ k, fastSigning t i p ts m = .ask (.spend p.key p.A m) k ∧ ∀ y, Picky (k y) := by
  refine ⟨_, Short.short_eq t p ts i m, fun mu r l => ⟨rfl, fun pick => ?_⟩⟩
  unfold Short.onPicks
  split
  exacts [trivial, fun _ _ _ _ _ _ => trivial]
/-- The state in which a short phase starts on the batch a, and the state in which it takes the reply r. -/
def opens (s : State G) (c : ℕ) (a : OnlineRun G) (left : ReadyBatch) (met : ℕ) (ts : List ℕ) (msg : Bytes) : State G := { s with
  attemptsSpent := met, runs := s.runs.set c { a with result := some (some left) } ++
    [⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩] }
def takes (s : State G) (c : ℕ) (a : OnlineRun G) (r : Broadcast G) : State G := { s with
  runs := s.runs.set c { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, fast.waits := s.fast.waits.filter (·.1 ≠ c) }
theorem brief_open (c ts msg x) (s : State G) (a pool left met) : All (fun y => Briefs False s.runs.length (opens s c a left met ts msg) y.2 ∧
    y.2.stored = s.stored ∧ (Waited s → Waited y.2)) (State.fastSettle bared s.runs.length x (fastSigning a.transcript.task a.party pool ts msg) (opens s c a left met ts msg)) := by
  obtain ⟨k, e, hk⟩ := short_picky a.transcript.task a.party pool ts msg
  rw [e]
  simp only [State.fastSettle]
  rcases (opens s c a left met ts msg).runs[s.runs.length]? with _ | b
  · exact .ret ⟨.refl _, rfl, id⟩
  refine All.bind (V := fun y => ∃ v, y.2 = { opens s c a left met ts msg with sessions := v }) ((all_true _).map fun _ _ => ⟨_, rfl⟩)
    fun y ⟨v, u⟩ => (brief_all _ x _ y.2).mono fun z g => ?_
  have q := g.picky (hk _)
  rw [u] at g q
  exact ⟨⟨g.tags, g.met, g.recs, g.runs, g.marks, nofun⟩, q.1, q.2.2.2⟩
theorem brief_core (c ts msg x) (w : World G) (s : State G) : All (fun y => y.2.1 = w ∧ (y.2.2 = s ∨ ∃ a left met, s.runs[c]? = some a ∧
    Briefs False s.runs.length (opens s c a left met ts msg) y.2.2 ∧ y.2.2.stored = s.stored ∧ (Waited s → Waited y.2.2))) ((StepCall.fastSign c ts msg x).answer (w, s)) := by
  simp only [StepCall.answer, State.answer]
  repeat' split
  all_goals first | exact .ret ⟨rfl, .inl rfl⟩ | exact (brief_open c ts msg x s _ _ _ _).map fun _ h => ⟨rfl, .inr ⟨_, _, _, ‹_›, h⟩⟩
theorem onward_core (c r x) (w : World G) (s : State G) : All (fun y => y.2.1 = w ∧ (y.2.2 = s ∨ ∃ a, s.runs[c]? = some a ∧
    Briefs (Waited s) c (takes s c a r) y.2.2)) ((StepCall.fastNext c r x).answer (w, s)) := by
  simp only [StepCall.answer, State.answer]
  split
  · rename_i a k e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    refine (brief_all c x (k r 0) _).map fun y g => ⟨rfl, .inr ⟨a, e1, g.tags, g.met, g.recs, g.runs, g.marks, fun h => g.picky ?_⟩⟩
    obtain ⟨l₁, l₂, u, -⟩ := List.lookup_eq_some_iff.1 e2
    exact h (c, k) (by simp [u]) r 0
  · exact .ret ⟨rfl, .inl rfl⟩
theorem settle_side (w) (c : ℕ) (F : PostCommit G (Option ReadyBatch)) (s : State G) :
    All (fun y => y.2.fast = s.fast ∧ y.2.runs.length = s.runs.length) (State.settle (hooks w) c F s) := by
  induction F generalizing s with
  | done b => exact .ret ⟨rfl, List.length_modify ..⟩
  | fail => exact .ret ⟨rfl, rfl⟩
  | send m k _ => simp only [State.settle]; cases s.runs[c]? <;> first | exact .ret ⟨rfl, rfl⟩ | exact .ret ⟨rfl, List.length_set⟩
  | ask x k ih =>
    simp only [State.settle]
    rcases s.runs[c]? with _ | a
    · exact .ret ⟨rfl, rfl⟩
    refine All.bind (V := fun y => y.2.fast = s.fast ∧ y.2.runs = s.runs) ?_ fun y v => (ih y.1 y.2).mono fun _ u => ⟨u.1.trans v.1, v.2 ▸ u.2⟩
    cases x
    case store | report => exact .ret ⟨rfl, rfl⟩
    all_goals exact (all_true _).map fun _ _ => ⟨rfl, rfl⟩
theorem early_side (v) (w : World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G)) (s : State G) :
    All (fun y => y.2.fast = s.fast) ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a F).run s) := by
  have enter (e : Entry G) : All (fun y => y.2.fast = s.fast) (State.enter (hooks v) e s) := by
    unfold State.enter
    dsimp only
    split
    · rw [bind_map_left]; exact (all_true _).bind fun _ _ => (settle_side v _ _ _).mono fun _ h => h.1
    all_goals exact (settle_side v _ _ _).mono fun _ h => h.1
  cases F
  case done κ =>
    simp only [World.settle, World.commit]
    rcases Transcript.sid _ with _ | I
    · exact .ret rfl
    simp only [Option.elim]
    split <;> exact (enter _).map fun _ e => e
  all_goals exact .ret rfl
def Made : StepCall G → Prop
  | .move (.reply ..) | .move (.online (.next ..)) | .move (.online (.fastSign ..)) | .move (.online (.fastNext ..)) => False | _ => True
def OfShort : StepCall G → Prop | .fastSign .. | .fastNext .. => True | _ => False
theorem core_peek (c r) (z : GameState G) : All (fun y => y.2 = z) ((StepCall.move (.online (.peek c r))).answer z) := by
  obtain ⟨w, s⟩ := z
  simp only [StepCall.answer, host, MoulinHelped.answer]
  refine All.map (V := fun y => y.1.2 = w ∧ y.2 = s) ?_ fun _ h => Prod.ext h.1 h.2
  refine All.map (p := State.answer realHooks (.peek c r) s) (V := fun y => y.2 = s) ?_ fun _ h => ⟨rfl, h⟩
  simp only [State.answer]
  split
  exacts [(all_true _).map fun _ _ => rfl, .ret rfl]
/-- Only the moves of a short phase change what the steps keep of short phases. -/
theorem core_side (x : StepCall G) (hx : Made x) (hb : ¬ OfShort x) (z : GameState G) :
    All (fun y => y.2.2.fast = z.2.fast) (x.answer z) := by
  obtain ⟨w, s⟩ := z
  rcases x with (⟨j, t⟩ | _ | c | _ | (o | _ | ⟨c, ts, msg⟩ | _ | _ | _ | ⟨c, r⟩)) | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | _ | _ <;>
    first | exact hx.elim | exact absurd trivial hb | skip
  · simp only [StepCall.answer, host, MoulinHelped.answer]
    refine All.map (V := fun y => y.2.fast = s.fast) ?_ fun _ h => h
    show All _ ((ite _ _ _ : StateT _ _ _).run s)
    split
    exacts [early_side (fun _ => drawWideMask) _ _ _ _ s, .ret rfl]
  · simp only [StepCall.answer, host, MoulinHelped.answer]
    cases w.runs[c]? <;> exact .ret rfl
  · exact .ret rfl
  · exact .ask fun _ => .ret rfl
  · simp only [StepCall.answer, host, MoulinHelped.answer]
    refine All.map (V := fun y => y.2.fast = s.fast) ?_ fun _ h => h
    refine All.map (p := State.answer realHooks (.sign c ts msg) s) (V := fun y => y.2.fast = s.fast) ?_ fun _ h => h
    simp only [State.answer]
    repeat' split
    all_goals first | exact .ret rfl | exact (settle_side (fun _ => drawWideMask) _ _ _).mono fun _ h => h.1
  · exact .ret rfl
  · exact (core_peek c r _).mono fun _ e => e ▸ rfl
  · simp only [StepCall.answer]
    repeat' split
    all_goals first | exact .ret rfl | exact (early_side _ _ _ _ _ s).map fun _ h => h
  · simp only [StepCall.answer]
    repeat' split
    all_goals try exact .ret rfl
    next y _ =>
    refine All.map (V := fun y => y.2.fast = s.fast) ?_ fun _ h => h
    cases y
    exacts [.ret rfl, (settle_side (fun _ => drawWideMask) _ _ _).mono fun _ h => h.1]
theorem core_waited (x : StepCall G) (hx : Made x) (z : GameState G) (h : Waited z.2) : All (fun y => Waited y.2.2) (x.answer z) := by
  by_cases hb : OfShort x
  swap
  · exact (core_side x hx hb z).mono fun _ e => by unfold Waited; rw [e]; exact h
  obtain ⟨w, s⟩ := z
  cases x <;> try exact hb.elim
  · refine (brief_core _ _ _ _ w s).mono ?_
    rintro _ ⟨-, e | ⟨_, _, _, -, -, -, u⟩⟩
    exacts [e ▸ h, u h]
  · refine (onward_core _ _ _ w s).mono ?_
    rintro _ ⟨-, e | ⟨_, -, g⟩⟩
    exacts [e ▸ h, (g.picky h).2.2.2 fun y hy => h y (List.mem_of_mem_filter hy)]
theorem core_all (x : StepCall G) (hx : Made x) (z : GameState G) :
    All (fun y => (Bare' z.1 → Bare' y.2.1) ∧ More (x matches .next .. | .fastNext ..) z.2 y.2.2) (x.answer z) := by
  obtain ⟨w, s⟩ := z
  rcases x with (⟨j, t⟩ | _ | c | _ | (o | _ | ⟨c, ts, msg⟩ | _ | _ | _ | ⟨c, r⟩)) | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ <;> try exact hx.elim
  · simp only [StepCall.answer, host, MoulinHelped.answer]
    refine All.map (V := fun y => (Bare' w → Bare' y.1.2) ∧ y.2.stored = s.stored) ?_ fun _ h => ⟨h.1, .same h.2⟩
    show All _ ((ite _ _ _ : StateT _ _ _).run s)
    split
    exacts [(early_settle (fun _ => drawWideMask) _ _ _ _ s).mono fun _ h => h, .ret ⟨id, rfl⟩]
  · simp only [StepCall.answer, host, MoulinHelped.answer]
    cases w.runs[c]? <;> exact .ret ⟨id, .same rfl⟩
  · exact .ret ⟨id, .same rfl⟩
  · exact .ask fun _ => .ret ⟨id, .same rfl⟩
  · simp only [StepCall.answer, host, MoulinHelped.answer]
    refine All.map (V := fun y => y.1.2 = w ∧ y.2.stored = s.stored) ?_ fun _ h => ⟨h.1 ▸ id, .same h.2⟩
    refine All.map (p := State.answer realHooks (.sign c ts msg) s) (V := fun y => y.2.stored = s.stored) ?_ fun _ h => ⟨rfl, h⟩
    simp only [State.answer]
    repeat' split
    all_goals first
      | exact .ret rfl
      | exact (settle_more (late := False) _ _ _ (by exact ⟨nofun, fun _ => trivial⟩) _).mono fun _ ⟨_, e, u⟩ => by rw [e, u id]; rfl
  · exact .ret ⟨id, .same rfl⟩
  · exact (core_peek c r _).mono fun _ e => e ▸ ⟨id, .same rfl⟩
  · simp only [StepCall.answer]
    repeat' split
    all_goals first | exact .ret ⟨id, .same rfl⟩ | exact (early_settle _ _ _ _ _ s).map fun _ h => ⟨h.1, .same h.2⟩
  · simp only [StepCall.answer]
    repeat' split
    all_goals try exact .ret ⟨id, .same rfl⟩
    next y _ =>
    refine All.map (V := fun y => More True s y.2) ?_ fun _ ⟨n, e, _⟩ => ⟨id, n, e, fun u => absurd trivial u⟩
    cases y
    exacts [.ret (.same rfl), (settle_more (fun _ => drawWideMask) _ _ (unstored_true _) _).mono fun _ h => h]
  · refine (brief_core _ _ _ _ w s).mono ?_
    rintro ⟨_, _, _⟩ ⟨rfl, e | ⟨_, _, _, -, -, u, -⟩⟩
    exacts [⟨id, .same (congrArg _ e)⟩, ⟨id, .same u⟩]
  · refine (onward_core _ _ _ w s).mono ?_
    rintro ⟨_, _, _⟩ ⟨rfl, e | ⟨_, -, g⟩⟩
    exacts [⟨id, .same (congrArg _ e)⟩, ⟨id, let ⟨n, e, _⟩ := g.recs; ⟨n, e, fun u => absurd rfl u⟩⟩]
end Refine.Helped.Cored
