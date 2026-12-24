import Refine.MoulinHelped.Join.LinkedCore
import MoulinHelped.Proof.FlowStBasic
open Moulin.Proof.Box MoulinHelped
/-! # What the steps of the game keep about numbers, pools and tags -/
noncomputable section
namespace Refine.Helped.Cored
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup} {α β : Type} (X : Tables)

/-- Each value of p at the tables meets V. -/
inductive AllX (V : α → Prop) : Box.X α → Prop
  | ret {a} : V a → AllX V (.ret a)
  | ask {q k} : AllX V (k (X.ora q)) → AllX V (.ask q k)
  | draw {γ : Type} {p : PMF γ} {k} : (∀ y, AllX V (k y)) → AllX V (.draw p k)
variable {X}
theorem AllX.run {V : α → Prop} {p : Box.X α} (h : AllX X V p) (ch : Pick) :
    ∀ f, V (runC ch (fun (q : Ora) (_ : Unit) (f : Feed) => (X.ora q, (), f)) p () f).1 := by
  induction h with
  | ret a => exact fun _ => a
  | ask _ ih => exact fun _ => ih _
  | draw _ ih => exact fun _ => ih _ _
theorem AllX.bind {V : α → Prop} {W : β → Prop} {p : Box.X α} (h : AllX X V p) {g : α → Box.X β}
    (hg : ∀ a, V a → AllX X W (g a)) : AllX X W (p >>= g) := by
  induction h with
  | ret a => exact hg _ a
  | ask _ ih => exact .ask ih
  | draw _ ih => exact .draw ih
theorem AllX.map {V : α → Prop} {W : β → Prop} {p : Box.X α} (h : AllX X V p) {g : α → β} (hg : ∀ a, V a → W (g a)) :
    AllX X W (g <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun a v => .ret (hg a v)
theorem AllX.mono {V W : α → Prop} {p : Box.X α} (h : AllX X V p) (e : ∀ a, V a → W a) : AllX X W p := by
  induction h with
  | ret a => exact .ret (e _ a)
  | ask _ ih => exact .ask ih
  | draw _ ih => exact .draw ih
theorem allX_true (p : Box.X α) : AllX X (fun _ => True) p := by
  induction p with
  | ret a => exact .ret trivial
  | ask q k ih => exact .ask (ih _)
  | draw p k ih => exact .draw ih

theorem All.toX {V : α → Prop} {p : Box.X α} (h : All V p) : AllX X V p := by
  induction h with
  | ret a => exact .ret a
  | ask _ ih => exact .ask (ih _)
  | draw _ ih => exact .draw ih

variable (X)
/-- The pool is on the key of the batch, with its matrix. -/
def PoolOf (t : MoulinHelped.Task G) (p : ReadyBatch) : Prop := ∃ S K, t = .batch S p.key K ∧ p.A = X.ora (.a p.key.rho)
def Answers : (x : Ask) → x.Ans → Prop | .matrix rho, A => A = X.ora (.a rho) | _, _ => True
/-- Each pool in which the steps end is on the key of the batch. -/
def Pools (t : MoulinHelped.Task G) : PostCommit G (Option ReadyBatch) → Prop
  | .done b => ∀ p ∈ b, PoolOf X t p
  | .fail => True
  | .send _ k => ∀ r l, Pools t (k r l)
  | .ask x k => ∀ y, Answers X x y → Pools t (k y)
/-- The number of a late run names the identifier of its session among those that have passed. -/
def Named (w : World G) (a : OnlineRun G) : Prop := a.transcript.past ≠ [] ∧
  ∃ y ∈ w.committed[a.own.1]?, y.1.2.2 = (a.transcript.reply 1).sid ∧ ((a.transcript.task matches .keygen _) = true → (y.1.1 matches .keygen _) = true)
def Fine (w : World G) (a : OnlineRun G) : Prop :=
  Named w a ∧ (∀ p, a.result = some (some p) → PoolOf X a.transcript.task p) ∧ ∀ k ∈ a.wait, ∀ r l, Pools X a.transcript.task (k r l)
structure Sound (z : GameState G) : Prop where
  plain : ∀ a ∈ z.1.runs, ∀ r ∈ a.transcript.past, r.request.1 = []
  late : ∀ a ∈ z.2.runs, Fine X z.1 a
/-- A tag that opens no online phase. -/
def Dull (τ : Tag G) : Prop := ∀ r ∈ τ.2.1.past.head?, r.request.1 = []
/-- The list of passed identifiers grows at its end, and new tags are dull. -/
def Later (z z' : GameState G) : Prop := z.1.committed <+: z'.1.committed ∧ ∀ τ ∈ z'.2.tags, τ ∈ z.2.tags ∨ Dull τ
variable {X}
theorem Later.refl (z : GameState G) : Later z z := ⟨List.prefix_refl _, fun _ h => .inl h⟩
theorem Later.trans {a b c : GameState G} (h : Later a b) (h' : Later b c) : Later a c :=
  ⟨h.1.trans h'.1, fun τ m => (h'.2 τ m).elim (h.2 τ) .inr⟩
theorem Named.grow {w w' : World G} {a} (h : Named w a) (e : w.committed <+: w'.committed) : Named w' a := by
  obtain ⟨u, y, hy, v⟩ := h
  obtain ⟨t, e⟩ := e
  exact ⟨u, y, by rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]; exact hy, v⟩
theorem reply_one_cons (t : MoulinHelped.Task G) (r : Broadcast G) {past : List (Broadcast G)} (h : past ≠ []) :
    (⟨t, r :: past⟩ : Transcript G).reply 1 = (⟨t, past⟩ : Transcript G).reply 1 := by
  obtain ⟨x, l, rfl⟩ : ∃ x l, past = l ++ [x] := ⟨_, _, (List.dropLast_append_getLast h).symm⟩
  simp [Transcript.reply]

theorem pools_none {γ : Type} (t : MoulinHelped.Task G) (F : PostCommit G γ) : Pools X t ((fun _ => none) <$> F) := by
  induction F with
  | done b => exact nofun
  | fail => trivial
  | send m k ih => exact ih
  | ask x k ih => exact fun y _ => ih y
theorem pools_bind {γ : Type} (t : MoulinHelped.Task G) (F : PostCommit G γ) {g : γ → PostCommit G (Option ReadyBatch)} (hg : ∀ a, Pools X t (g a)) : Pools X t (F >>= g) := by
  induction F with
  | done b => exact hg b
  | fail => trivial
  | send m k ih => exact ih
  | ask x k ih => exact fun y _ => ih y
theorem pools_loading (S key K) (i word told) : Pools X (.batch S key K : MoulinHelped.Task G) (some <$> openMaskedKey (.batch S key K) i key word told) := by
  show Pools X _ ((openBatched _ _ _ _ _ _ >>= _) >>= _)
  rw [PartySteps.st_bind_assoc]
  refine pools_bind _ _ fun ⟨d, _⟩ => ?_
  rintro A rfl p ⟨⟩; exact ⟨S, K, rfl, rfl⟩

/-- The runs of s' are fine, and its new tags are dull. -/
def Good (X : Tables) (w : World G) (s s' : State G) : Prop := (∀ a ∈ s'.runs, Fine X w a) ∧ ∀ τ ∈ s'.tags, τ ∈ s.tags ∨ Dull τ
theorem settle_good (v) (w : World G) (c : ℕ) (F : PostCommit G (Option ReadyBatch)) (s : State G) (h : ∀ a ∈ s.runs, Fine X w a)
    (hF : ∀ a, s.runs[c]? = some a → Pools X a.transcript.task F ∧ ∀ r ∈ a.transcript.past.head?, r.request.1 = []) :
    AllX X (fun y => Good X w s y.2) (State.settle (hooks v) c F s) := by
  induction F generalizing s with
  | done b =>
    refine .ret ⟨fun a ha => ?_, fun _ m => .inl m⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ha
    rw [List.getElem?_modify] at hi
    rcases e : s.runs[i]? with _ | a₀ <;> rw [e] at hi <;> cases hi
    have := h a₀ (List.mem_of_getElem? e)
    show Fine X w (if c = i then _ else a₀)
    split
    · rename_i u; subst u
      refine ⟨this.1, fun p hp => (hF a₀ e).1 p ?_, this.2.2⟩
      cases b <;> cases hp; rfl
    · exact this
  | fail => exact .ret ⟨h, fun _ m => .inl m⟩
  | send m k _ =>
    simp only [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .ret ⟨h, fun _ m => .inl m⟩
    have := h a (List.mem_of_getElem? e)
    refine .ret ⟨fun b hb => (List.mem_or_eq_of_mem_set hb).elim (h b) fun u => ?_, fun τ hτ => ?_⟩
    · rw [u, e]; exact ⟨this.1, this.2.1, by rintro _ ⟨⟩; exact (hF a e).1⟩
    · simp only [Run.send, e, Option.getD_some] at hτ
      split at hτ
      · exact (List.mem_cons.1 hτ).elim (fun u => .inr (u ▸ (hF a e).2)) .inl
      · exact .inl hτ
  | ask x k ih =>
    simp only [State.settle]
    rcases e : s.runs[c]? with _ | a
    · exact .ret ⟨h, fun _ m => .inl m⟩
    refine AllX.bind (V := fun y => y.2.runs = s.runs ∧ y.2.tags = s.tags ∧ Answers X x y.1) ?_ fun y v =>
      (ih y.1 y.2 (v.1 ▸ h) fun b hb => ⟨(hF b (v.1 ▸ hb)).1 _ v.2.2, (hF b (v.1 ▸ hb)).2⟩).mono fun _ g => ⟨g.1, v.2.1 ▸ g.2⟩
    cases x
    case matrix => exact .ask (.ret ⟨rfl, rfl, rfl⟩)
    case store | report => exact .ret ⟨rfl, rfl, trivial⟩
    all_goals exact (allX_true _).map fun _ _ => ⟨rfl, rfl, trivial⟩
theorem enter_good (v) (w : World G) (e : Entry G) (s : State G) (h : ∀ a ∈ s.runs, Fine X w a)
    (hn : ∀ own, Named w ⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩) (hp : ∀ r ∈ e.transcript.past.head?, r.request.1 = []) :
    AllX X (fun y => Good X w s y.2) (State.enter (hooks v) e s) := by
  have fin (p : PostCommit G (Option ReadyBatch)) (hP : Pools X e.transcript.task p) (own) : AllX X (fun y => Good X w s y.2)
      (State.settle (hooks v) s.runs.length p { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩] }) :=
    settle_good v w _ p { s with runs := s.runs ++ [⟨e.party, e.transcript, (e.runNo, own), [], none, none⟩] } (fun a ha => (List.mem_append.1 ha).elim (h a) fun u => by
        rw [List.mem_singleton.1 u]; exact ⟨hn own, nofun, nofun⟩)
      fun a u => by rw [List.getElem?_concat_length] at u; cases u; exact ⟨hP, hp⟩
  unfold State.enter
  dsimp only
  split <;> rename_i u
  · rw [bind_map_left]; exact (allX_true _).bind fun _ _ => fin _ (pools_none _ _) _
  · exact fin _ (by rw [u]; exact pools_loading _ _ _ _ _ _) _
  · exact fin _ (pools_none _ _) _

theorem after_facts {d : Transcript G} (h : d.past ≠ []) (hp : ∀ r ∈ d.past, r.request.1 = []) :
    d.afterCommit.past ≠ [] ∧ d.afterCommit.reply 1 = d.reply 1 ∧ (∀ r ∈ d.afterCommit.past.head?, r.request.1 = []) ∧
      ((d.afterCommit.task matches .keygen _) = true → (d.task matches .keygen _) = true) := by
  unfold Transcript.afterCommit
  split
  · exact ⟨h, rfl, fun r hr => hp r (List.mem_of_mem_head? hr), id⟩
  obtain ⟨t, past⟩ := d
  obtain ⟨x, l, e⟩ : ∃ x l, past.reverse = x :: l := List.exists_cons_of_ne_nil (by simpa using h)
  refine ⟨by simp, by simp [Transcript.reply, e], fun r hr => ?_, ?_⟩
  · have hr := List.mem_of_mem_head? hr
    simp only [List.mem_reverse, List.mem_append, List.mem_cons] at hr
    rcases hr with hr | rfl | hr
    · exact hp r (List.mem_reverse.1 (List.mem_of_mem_take hr))
    · unfold Transcript.reply
      rcases u : past.reverse[7 - 1]? with _ | y
      · rw [List.getD_eq_getElem?_getD, u]; rfl
      · rw [List.getD_eq_getElem?_getD, u]; exact hp y (List.mem_reverse.1 (List.mem_of_getElem? u))
    · exact hp r (List.mem_reverse.1 (List.mem_of_mem_drop hr))
  · rcases t with _ | ⟨_, _, ⟨_, _ | _, _, _⟩⟩ | _ <;> simp [Task.afterCommit]
theorem idx_passed {l : List (SessionId G × (Party G → OutputShares))} {I : SessionId G} (h : I ∈ l.map (·.1)) :
    ∃ y ∈ l[(l.map (·.1)).idxOf I]?, y.1 = I := by
  have hi := List.idxOf_lt_length_of_mem h
  have e := List.getElem_idxOf hi
  rw [List.getElem_map] at e
  exact ⟨_, List.getElem?_eq_getElem (by simpa using hi), e⟩
theorem early_sound (v) (w : World G) (c : ℕ) (a : PrepRun G) (F : PreCommit G (PrepResult G)) (s : State G) (h : Sound X (w, s))
    (ha : ∀ r ∈ a.transcript.past, r.request.1 = []) :
    AllX X (fun y => Sound X (y.1.2, y.2) ∧ Later (w, s) (y.1.2, y.2)) ((w.settle (mode (hooks v) fun _ _ _ => pure 0) c a F).run s) := by
  have set (b : PrepRun G) (hb : b.transcript = a.transcript) : ∀ x ∈ w.runs.set c b, ∀ r ∈ x.transcript.past, r.request.1 = [] := fun x hx =>
    (List.mem_or_eq_of_mem_set hx).elim (h.plain x) fun u => by rw [u, hb]; exact ha
  cases F
  case done κ =>
    simp only [World.settle, World.commit]
    rcases e : Transcript.sid _ with _ | I
    · exact .ret ⟨⟨set _ rfl, h.late⟩, .refl _⟩
    simp only [Option.elim]
    have hne : a.transcript.past ≠ [] := by intro u; simp [Transcript.sid, u] at e
    obtain ⟨f1, f2, f3, f4⟩ := after_facts hne ha
    have hI : I.2.2 = (a.transcript.reply 1).sid ∧ I.1 = a.transcript.task := by
      obtain ⟨x, l, u⟩ : ∃ x l, a.transcript.past = l ++ [x] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
      simp only [Transcript.sid, u, List.getLast?_concat, Option.map_some, Option.some.injEq] at e
      subst e; simp [Transcript.reply, u]
    have go (w' : World G) (hw : w.committed <+: w'.committed) (hr : w'.runs = w.runs.set c { a with result := κ }) (hm : I ∈ w'.committed.map (·.1))
        (of told out) : AllX X (fun y => Sound X (w', y.2) ∧ Later (w, s) (w', y.2))
          (State.enter (hooks v) ⟨a.party, a.transcript.afterCommit, (w'.committed.map (·.1)).idxOf I, of, told, out⟩ s) := by
      refine (enter_good v w' _ s (fun b hb => let g := h.late b hb; ⟨g.1.grow hw, g.2⟩) (fun own => ?_) f3).mono
        fun y g => ⟨⟨hr ▸ set _ rfl, g.1⟩, hw, g.2⟩
      obtain ⟨y, hy, u⟩ := idx_passed hm
      exact ⟨f1, y, hy, by rw [u, hI.1]; exact (congrArg Broadcast.sid f2).symm, fun m => by rw [u, hI.2]; exact f4 m⟩
    split
    · rename_i u
      refine (go { w with runs := w.runs.set c { a with result := κ } } (List.prefix_refl _) rfl ?_ _ _ _).map fun _ e => e
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 u
      exact List.mem_map.2 ⟨(I, x), List.lookup_eq_some_iff.1 hx |>.elim fun l₁ ⟨l₂, e, _⟩ => by simp at e ⊢; simp [e], rfl⟩
    · exact (go { w with runs := w.runs.set c { a with result := κ }, committed := w.committed ++ [(I, 0)] } (List.prefix_append _ _) rfl
        (by simp) _ _ _).map fun _ e => e
  all_goals exact .ret ⟨⟨set _ rfl, h.late⟩, .refl _⟩
/-- The calls of the steps that open no online phase. -/
def Quiet : StepCall G → Prop
  | .move (.reply ..) | .move (.online (.next ..)) | .move (.online (.sign ..)) | .move (.online (.fastSign ..)) | .move (.online (.fastNext ..))
  | .fastSign .. => False
  | .reply _ r .. | .next _ r _ | .fastNext _ r _ => r.request.1 = []
  | _ => True
theorem core_sound' (x : StepCall G) (hx : Quiet x) (hb : ¬ OfShort x) (z : GameState G) (h : Sound X z) :
    AllX X (fun y => Sound X y.2 ∧ Later z y.2) (x.answer z) := by
  obtain ⟨w, s⟩ := z
  rcases x with (⟨j, t⟩ | _ | c | _ | (o | _ | ⟨c, ts, msg⟩ | _ | _ | _ | ⟨c, r⟩)) | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ <;> first | exact hx.elim | exact absurd trivial hb | skip
  · simp only [StepCall.answer, host, MoulinHelped.answer]
    refine AllX.map (V := fun y => Sound X (y.1.2, y.2) ∧ Later (w, s) (y.1.2, y.2)) ?_ fun _ h => h
    show AllX _ _ ((ite _ _ _ : StateT _ _ _).run s)
    split
    · exact early_sound (fun _ => drawWideMask) { w with runs := w.runs ++ [_] } _ _ _ s ⟨fun a ha => (List.mem_append.1 ha).elim (h.plain a) fun u r hr => (by
        rw [List.mem_singleton.1 u] at hr; cases hr), h.late⟩ fun r hr => by cases hr
    · exact .ret ⟨h, .refl _⟩
  · simp only [StepCall.answer, host, MoulinHelped.answer]
    rcases e : w.runs[c]? with _ | a
    · exact .ret ⟨h, .refl _⟩
    · exact .ret ⟨⟨fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h.plain x) fun u => u ▸ h.plain a (List.mem_of_getElem? e),
        h.late⟩, .refl _⟩
  · exact .ret ⟨h, .refl _⟩
  · exact .ask (.ret ⟨h, .refl _⟩)
  · exact .ret ⟨h, .refl _⟩
  · exact (core_peek c r _).toX.mono fun _ e => by rw [e]; exact ⟨h, .refl _⟩
  · simp only [StepCall.answer]
    split
    swap
    · exact .ret ⟨h, .refl _⟩
    next a ha =>
    have pa := h.plain a (List.mem_of_getElem? ha)
    split
    · exact (early_sound _ _ _ _ _ s h fun r' hr => (List.mem_cons.1 hr).elim (fun u => by rw [u]; exact hx) (pa r')).map fun _ h => h
    · exact .ret ⟨⟨fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h.plain x) fun u => u ▸ pa, h.late⟩, .refl _⟩
  · simp only [StepCall.answer]
    repeat' split
    all_goals try exact .ret ⟨h, .refl _⟩
    next a ha _ y hy =>
    have fa := h.late a (List.mem_of_getElem? ha)
    have h' : ∀ b ∈ s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }, Fine X w b := fun b hb =>
      (List.mem_or_eq_of_mem_set hb).elim (h.late b) fun u => by
        rw [u]
        obtain ⟨⟨n1, y, hy, n2, n3⟩, f2, -⟩ := fa
        exact ⟨⟨nofun, y, hy, n2.trans (congrArg Broadcast.sid (reply_one_cons _ r n1).symm), n3⟩, f2, nofun⟩
    refine AllX.map (V := fun y => Good X w s y.2) ?_ fun _ g => ⟨⟨h.plain, g.1⟩, List.prefix_refl _, g.2⟩
    rcases y with y | F
    · exact .ret ⟨h', fun _ m => .inl m⟩
    refine settle_good (fun _ => drawWideMask) w _ _ { s with runs := s.runs.set c _ } h' fun b hb => ?_
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at hb
    cases hb
    refine ⟨?_, by rintro _ ⟨⟩; exact hx⟩
    simp only [Run.heard, Run.take, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hy
    obtain ⟨kf, hk, ⟨m, b⟩, -, u⟩ := hy
    dsimp only at u
    generalize (if m.spread = true then p.received false else r.list) = lst at u
    split at u
    · cases u
    · generalize Finset.min (α := Party G) _ = o at u
      cases o <;> cases u
      exact fa.2.2 kf hk _ _
theorem core_sound (x : StepCall G) (hx : Quiet x) (z : GameState G) (h : Sound X z) :
    AllX X (fun y => Sound X y.2 ∧ Later z y.2) (x.answer z) := by
  by_cases hb : OfShort x
  swap
  · exact core_sound' x hx hb z h
  obtain ⟨w, s⟩ := z
  cases x <;> first | exact hb.elim | exact hx.elim | skip
  rename_i c r x
  refine (onward_core c r x w s).toX.mono ?_
  rintro ⟨_, w', s'⟩ ⟨e0, g⟩
  obtain rfl : w = w' := e0.symm
  rcases g with rfl | ⟨a, ha, g⟩
  · exact ⟨h, .refl _⟩
  have at' : (takes s c a r).runs[c]? = some { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ } := List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨⟨n1, y, hy, n2, n3⟩, f2⟩ := h.late a (List.mem_of_getElem? ha)
  have fine (log) : Fine X w { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, log := log } :=
    ⟨⟨nofun, y, hy, n2.trans (congrArg Broadcast.sid (reply_one_cons _ r n1).symm), n3⟩, f2⟩
  have all : ∀ b ∈ (takes s c a r).runs, Fine X w b := fun b hb => (List.mem_or_eq_of_mem_set hb).elim (h.late b) fun u => by rw [u]; exact fine _
  refine ⟨⟨h.plain, fun b hb => ?_⟩, List.prefix_refl _, fun τ u => .inl (g.tags ▸ u :)⟩
  rcases g.runs with e | ⟨a', log, e', e⟩
  · exact all b (e ▸ hb)
  · cases at'.symm.trans e'
    exact (List.mem_or_eq_of_mem_set (e ▸ hb)).elim (all b) fun u => by rw [u]; exact fine _
end Refine.Helped.Cored
