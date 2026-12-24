-- Counterpart under static corruption: `MoulinHelped.Proof.LinkStepWorld`.
import Shared.Games.Base.Mean
import MoulinHelped.Adaptive.Static.Proof.FlowMove
import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepReads
import MoulinHelped.Adaptive.OnBytes.Proof.LinkWatch
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {tabs tabs' : Tabs G} {names names' : ℕ → Party G → Prop} {w w' : World G} {a a' : PrepRun G} {c : ℕ}

structure RunRel (tabs : Tabs G) (names : Party G → Prop) (a a' : PrepRun G) : Prop where
  eq : a' = { a with own := a'.own }
  ok : a.transcript.task.Ok
  handed : a.own.1.received = a'.own.1.received
  dith : ∀ c < seedCount a.transcript.task a.party, a.own.2 c = a'.own.2 c
  flow : ∀ k ∈ a.wait, ∀ r l, Reads a.transcript.task a.party (Outs a.transcript.task a.party) (k r l)
  keys : ∀ I ∈ a.transcript.sid, ∃ T ∈ tabs.lookup I, ∃ x : Party G → PairStreams × PairStreams,
    (∀ j ∈ (a.transcript.task.partyList ++ a.transcript.task.receiverList).erase a.party, a.own.1.named j = some (x j)) ∧ KeysAlike a.transcript.task a.party x
      fun j => (a'.own.1.named j).getD (if j ∈ G.corrupt then 0 else (T a.party j, T j a.party))
  names : ∀ j, a'.own.1.named j ≠ none → names j ∨ j ∈ G.corrupt ∨ a.party ∈ G.corrupt
  sent : a.wait.isSome → a.log ≠ []
  stands : a.wait.isSome → a.party ∉ G.corrupt
/-- The tables of half that belong to sessions of the steps, without those of pads. -/
def realOf (t : Tabs G) : Tabs G := t.filter fun y => decide (Real y.1)
theorem lookup_realOf {t : Tabs G} {I : SessionId G} (h : Real I) : (realOf t).lookup I = t.lookup I := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    obtain ⟨J, T⟩ := y
    by_cases hJ : Real J
    · simp only [realOf, List.filter_cons, decide_eq_true hJ, if_true, List.lookup_cons] at ih ⊢; rw [ih]
    · have ne : (I == J) = false := by simp only [beq_eq_false_iff_ne]; rintro rfl; exact hJ h
      simp only [realOf, List.filter_cons, decide_eq_false hJ, Bool.false_eq_true, if_false, List.lookup_cons, ne] at ih ⊢; exact ih
theorem real_of_lookup {t : Tabs G} {I : SessionId G} {T} (h : (realOf t).lookup I = some T) : Real I := by
  induction t with
  | nil => cases h
  | cons y t ih =>
    obtain ⟨J, T'⟩ := y
    by_cases hJ : Real J
    · simp only [realOf, List.filter_cons, decide_eq_true hJ, if_true, List.lookup_cons] at h ih
      by_cases e : I = J
      · exact e ▸ hJ
      · simp only [show (I == J) = false by simpa using e] at h; exact ih h
    · simp only [realOf, List.filter_cons, decide_eq_false hJ, Bool.false_eq_true, if_false] at h; exact ih h
theorem realOf_cons_real {t : Tabs G} {I : SessionId G} {T} (h : Real I) : realOf ((I, T) :: t) = (I, T) :: realOf t := by
  simp only [realOf, List.filter_cons, decide_eq_true h, if_true]
theorem realOf_cons_pad {t : Tabs G} {I : SessionId G} {T} (h : ¬ Real I) : realOf ((I, T) :: t) = realOf t := by
  simp only [realOf, List.filter_cons, decide_eq_false h, Bool.false_eq_true, if_false]
theorem pad_not_real (l : Link G) : ¬ Real (padKey l) := fun ⟨_, h⟩ => h rfl
theorem real_rid {t : Task G} (ht : t.Ok) (r : Broadcast G) : Real (ridOf t r) := by
  obtain ⟨j, hj⟩ := ht.2.1
  exact ⟨j, by simp [ridOf, hj]⟩
structure WRel (names : ℕ → Party G → Prop) (tabs : Tabs G) (w w' : World G) : Prop where
  tables : w'.tables = realOf tabs
  tags : w'.tags = w.tags
  passed : w'.committed = w.committed
  len : w'.runs.length = w.runs.length
  runs : ∀ e a a', w.runs[e]? = some a → w'.runs[e]? = some a' → RunRel (realOf tabs) (names e) a a'

theorem RunRel.seat {n} (h : RunRel tabs n a a') : a'.party = a.party := by rw [h.eq]
theorem RunRel.dg {n} (h : RunRel tabs n a a') : a'.transcript = a.transcript := by rw [h.eq]
theorem RunRel.log {n} (h : RunRel tabs n a a') : a'.log = a.log := by rw [h.eq]
theorem RunRel.wait {n} (h : RunRel tabs n a a') : a'.wait = a.wait := by rw [h.eq]
theorem RunRel.alike {n} (h : RunRel tabs n a a') (ht : w'.tables = tabs) {I} (hI : a.transcript.sid = some I) :
    Alike a.transcript.task a.party (w.own a) (w'.own a') := by
  obtain ⟨T, hT, x, hx, u⟩ := h.keys I hI
  refine ⟨fun j hj => ?_, h.handed, h.dith⟩
  have := u j hj
  simp only [World.own, hx j hj, Option.getD_some, h.dg, h.seat, hI, ht, Option.bind_some, Option.mem_def.1 hT]
  exact this
theorem RunRel.mono {n n' : Party G → Prop} (h : RunRel tabs n a a') (hn : ∀ j, n j → n' j)
    (ht : ∀ I T, tabs.lookup I = some T → tabs'.lookup I = some T) : RunRel tabs' n' a a' :=
  { h with names := fun j u => (h.names j u).imp_left (hn j)
           keys := fun I hI => let ⟨T, hT, u⟩ := h.keys I hI; ⟨T, ht I T hT, u⟩ }
theorem WRel.get (h : WRel names tabs w w') (ha : w.runs[c]? = some a) : ∃ a', w'.runs[c]? = some a' ∧ RunRel (realOf tabs) (names c) a a' := by
  have l : c < w'.runs.length := h.len ▸ (List.getElem?_eq_some_iff.1 ha).1
  exact ⟨_, List.getElem?_eq_getElem l, h.runs c a _ ha (List.getElem?_eq_getElem l)⟩
theorem WRel.get' (h : WRel names tabs w w') (ha : w'.runs[c]? = some a') : ∃ a, w.runs[c]? = some a ∧ RunRel (realOf tabs) (names c) a a' := by
  have l : c < w.runs.length := h.len ▸ (List.getElem?_eq_some_iff.1 ha).1
  exact ⟨_, List.getElem?_eq_getElem l, h.runs c _ _ (List.getElem?_eq_getElem l) ha⟩
theorem WRel.miss (h : WRel names tabs w w') (ha : w.runs[c]? = none) : w'.runs[c]? = none := by
  rw [List.getElem?_eq_none_iff] at ha ⊢; exact h.len ▸ ha
theorem WRel.mono (h : WRel names tabs w w') (hn : ∀ e j, names e j → names' e j)
    (ht : ∀ I T, tabs.lookup I = some T → tabs'.lookup I = some T) : WRel names' tabs' w { w' with tables := realOf tabs' } :=
  ⟨rfl, h.tags, h.passed, h.len, fun e a a' u u' => (h.runs e a a' u u').mono (hn e) fun I T q => by
    have r := real_of_lookup q
    rw [lookup_realOf r] at q ⊢; exact ht I T q⟩
theorem WRel.set (h : WRel names tabs w w') (u : RunRel (realOf tabs) (names c) a a') {tags tags' : List (Tag G)} {passed passed'}
    (e1 : tags' = tags) (e2 : passed' = passed) : WRel names tabs { w with runs := w.runs.set c a, tags := tags, committed := passed }
      { w' with runs := w'.runs.set c a', tags := tags', committed := passed' } := by
  refine ⟨h.tables, e1, e2, by simp [h.len], fun e b b' hb hb' => ?_⟩
  by_cases ec : c = e
  · subst ec
    rw [List.getElem?_set_self'] at hb hb'
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb; obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb'
    exact u
  · rw [List.getElem?_set_ne ec] at hb hb'; exact h.runs e b b' hb hb'
theorem WRel.quit (h : WRel names tabs w w') (u : RunRel (realOf tabs) (names c) a a') :
    WRel names tabs { w with runs := w.runs.set c { a with wait := none } } { w' with runs := w'.runs.set c { a' with wait := none } } :=
  h.set (c := c) (a := { a with wait := none }) (a' := { a' with wait := none })
    { u with eq := (by rw [u.eq]), flow := fun _ hk => (by cases hk), sent := fun hk => (by cases hk), stands := fun hk => (by cases hk) } h.tags h.passed

abbrev plainMode (η : Hooks G X) := mode η fun _ _ _ => pure 0
def settled (η : Hooks G X) (w : World G) (c : ℕ) (a : PrepRun G) (y : PreCommit G (PrepResult G)) (s : State G) : X (Response G × GameState G) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (w.settle (plainMode η) c a y).run s
theorem settle_cases (hG : G.Ok) (h : WRel names tabs w w') (u : RunRel (realOf tabs) (names c) a a') (hs : a.party ∉ G.corrupt) {I} (hI : a.transcript.sid = some I)
    {y : PreCommit G (PrepResult G)} (hy : Reads a.transcript.task a.party (Outs a.transcript.task a.party) y) (s : State G) :
    (∃ x w₁ w₁', WRel names tabs w₁ w₁' ∧ ∀ η, settled η w c a y s = pure (x, w₁, s) ∧ settled η w' c a' y s = pure (x, w₁', s)) ∨
    ∃ κ e w₁ w₁', y = .done κ ∧ e.transcript.task = a.transcript.task.afterCommit ∧ WRel names tabs w₁ w₁' ∧ ∀ η,
      settled η w c a y s = (fun r => (r.1, w₁, r.2)) <$> State.enter η e s ∧
      settled η w' c a' y s = (fun r => (r.1, w₁', r.2)) <$> State.enter η e s := by
  have al := u.alike (w := w) h.tables hI
  have keep := h.set u h.tags h.passed
  cases y with
  | fail => exact .inl ⟨.quiet, _, _, keep, fun _ => ⟨rfl, rfl⟩⟩
  | ask x k => exact x.elim
  | send m k =>
    have e := hy.1 _ _ al
    refine .inl ⟨.sent (m.body (w.own a)), w.flown c a m k, w'.flown c a' m k, ?_, fun _ => ⟨rfl, by rw [e]; rfl⟩⟩
    exact h.set (c := c) (a := { a with wait := some k, log := (m, m.body (w.own a)) :: a.log })
      (a' := { a' with wait := some k, log := (m, m.body (w'.own a')) :: a'.log })
      { u with eq := by rw [← e, u.eq], flow := fun _ hk => (by cases hk; exact hy.2), sent := fun _ => List.cons_ne_nil _ _, stands := fun _ => hs }
      (by rw [← e, u.seat, u.dg, h.tags]) h.passed
  | done κ =>
    let b : PrepRun G := { a with result := κ }; let b' : PrepRun G := { a' with result := κ }
    have ub : RunRel (realOf tabs) (names c) b b' := { u with eq := by simp only [b, b']; rw [u.eq] }
    have hw := h.set ub h.tags (passed := if (w.committed.lookup I).isSome then w.committed else w.committed ++ [(I, 0)])
      (passed' := if (w'.committed.lookup I).isSome then w'.committed else w'.committed ++ [(I, 0)]) (by rw [h.passed])
    have run (v : World G) (d : PrepRun G) (hd : d.transcript.sid = some I) (η : Hooks G X) : settled η v c d (.done κ) s =
        let v₁ : World G := { v with
          runs := v.runs.set c { d with result := κ }
          committed := if (v.committed.lookup I).isSome then v.committed else v.committed ++ [(I, 0)] }
        (fun r => (r.1, v₁, r.2)) <$> State.enter η (v₁.entryAt I { d with result := κ } κ) s := by
      rw [settled, settle_done, pass_eq _ _ (I := I) (a := { d with result := κ }) hd, World.firstAt]
      split_ifs with p
      · exact Law.bind_assoc (State.enter η _ s) _ _
      · exact Law.bind_assoc (State.enter η _ s) _ _
    refine .inr ⟨κ, _, _, _, rfl, Transcript.after_t _, hw, fun η => ⟨run w a hI η, (run w' a' (u.dg ▸ hI) η).trans ?_⟩⟩
    have o1 := hy _ _ al
    have o2 := late_eq hG u.ok al
    refine congrArg (fun e => _ <$> State.enter η e s) ?_
    have e1 : κ.out a.party (w'.own a') + Pi.single Output.pad (padOver a.party (a.transcript.task.padSet a.party) (w'.own a').streams .online) =
        κ.out a.party (w.own a) + Pi.single Output.pad (padOver a.party (a.transcript.task.padSet a.party) (w.own a).streams .online) := by rw [o1, o2]
    show (⟨a'.party, a'.transcript.afterCommit, _, _, κ.revealed, κ.out a'.party (w'.own a') + Pi.single Output.pad (padOver a'.party (a'.transcript.task.padSet a'.party) (w'.own a').streams .online) + _⟩ : Entry G) =
      ⟨a.party, a.transcript.afterCommit, _, _, κ.revealed, κ.out a.party (w.own a) + Pi.single Output.pad (padOver a.party (a.transcript.task.padSet a.party) (w.own a).streams .online) + _⟩
    simp only [h.passed, u.seat, u.dg, e1]
theorem after_make (t : Task G) : (t.afterCommit matches .keygen _) = (t matches .keygen _) := by
  rcases t with _ | ⟨_, _, _, _ | _, _, _⟩ | _ <;> rfl
theorem settle_hooks {η η' : Hooks G X} (h1 : @η.lift = @η'.lift) (h2 : η.before = η'.before) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) :
    ∀ s, State.settle η c p s = State.settle η' c p s := by
  induction p with
  | done b => exact fun _ => rfl
  | fail => exact fun _ => rfl
  | send m k ih => intro s; simp only [State.settle, h2]
  | ask x k ih => intro s; simp only [State.settle, h1, ih]
abbrev given (v : Vals) : Hooks G X := { realHooks with wideMask := fun _ => pure v }
theorem enter_other (e : Entry G) (s : State G) (v : Vals) (h : ¬ e.transcript.task matches .keygen _) :
    State.enter (given v) e s = State.enter realHooks e s := by
  unfold State.enter
  rcases ht : e.transcript.task with ρ | _ | _
  · simp [ht] at h
  all_goals simp only [pure_bind]; exact settle_hooks rfl rfl ..
theorem enter_make (e : Entry G) (s : State G) (h : e.transcript.task matches .keygen _) :
    State.enter realHooks e s = drawWideMask >>= fun v => State.enter (given v) e s := by
  unfold State.enter
  rcases ht : e.transcript.task with ρ | _ | _
  · simp only [map_pure, pure_bind, realHooks, bind_map_left]
    exact congrArg _ (funext fun v => settle_hooks rfl rfl ..)
  all_goals simp [ht] at h
end MoulinHelped.Adaptive.OnBytes.Linking.Step
