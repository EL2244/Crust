import MoulinHelped.Adaptive.OnBytes.Proof.LinkStepIdeal
import MoulinHelped.Adaptive.Static.Proof.FlowMove
import Common.Hops.Proof.Logged
/-! # The relay's lists of owners are the parties of the runs -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β γ Q : Type} {R : Q → Type}

theorem bind_leaves {P : β → Prop} {p : Prog Q R β} {f f' : β → Prog Q R γ} (h : Leaves P p) (e : ∀ b, P b → f b = f' b) :
    p >>= f = p >>= f' := by
  show p.bind f = p.bind f'
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (h b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun b => ih b (h b))
theorem lv_bind {P : β → Prop} {P' : γ → Prop} {p : Prog Q R β} {f : β → Prog Q R γ} (h : Leaves P p) (e : ∀ b, P b → Leaves P' (f b)) :
    Leaves P' (p >>= f) := by
  show Leaves P' (p.bind f)
  induction p with
  | ret a => exact e a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem lv_any (p : Prog Q R β) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem lv_map {P : β → Prop} {P' : γ → Prop} {p : Prog Q R β} {f : β → γ} (h : Leaves P p) (e : ∀ b, P b → P' (f b)) : Leaves P' (f <$> p) :=
  lv_bind h e
theorem set_party {δ : Type} {l : List δ} {f : δ → Party G} {c : ℕ} {a : δ} (h : ∀ b ∈ l[c]?, f b = f a) : (l.set c a).map f = l.map f := by
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
  split_ifs with e u
  · subst e; rw [List.getElem?_eq_getElem u, Option.map_some, Option.map_some, h _ (List.getElem?_eq_getElem u)]
  · subst e; rw [List.getElem?_eq_none (not_lt.1 u)]
  · rfl

abbrev sp (s : State G) : List (Party G) := s.runs.map (·.party)
abbrev wp (w : World G) : List (Party G) := w.runs.map (·.party)
def owners (z : Stand G) : Owners G := (wp z.w, sp z.s)
def Grown (j : Party G) (l l' : List (Party G)) : Prop := ∃ n, l' = l ++ .replicate n j
theorem Grown.of_eq {j : Party G} {l l' : List (Party G)} (h : l' = l) : Grown j l l' := ⟨0, by simp [h]⟩
theorem Grown.pad {j : Party G} {l l' : List (Party G)} (h : Grown j l l') : l ++ .replicate (l'.length - l.length) j = l' := by
  obtain ⟨n, rfl⟩ := h; simp

section
variable [Bad]
theorem serve_runs (s : State G) (a : OnlineRun G) (x : Ask) : Leaves (fun r => r.2.runs = s.runs) (s.serve a x) := by
  cases x <;> first | exact rfl | exact lv_map (lv_any _) fun _ _ => rfl
theorem settle_sp (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, Leaves (fun r => sp r.2 = sp s) (State.settle realHooks c p s) := by
  induction p with
  | done b =>
    intro s
    show sp _ = _
    refine List.ext_getElem? fun n => ?_
    simp only [sp, List.getElem?_map, List.getElem?_modify]
    cases s.runs[n]? <;> simp only [Option.map_none, Option.map_some, Functor.map]
    split_ifs <;> rfl
  | fail => exact fun _ => rfl
  | send m k ih =>
    intro s; simp only [State.settle]
    rcases ha : s.runs[c]? with _ | a
    · exact rfl
    · show sp _ = _
      simp only [ha, Option.getD_some]
      exact set_party fun b hb => by rw [ha] at hb; cases hb; rfl
  | ask x k ih =>
    intro s; simp only [State.settle]
    rcases ha : s.runs[c]? with _ | a
    · exact rfl
    · exact lv_bind (serve_runs s a x) fun y e => leaves_imp (ih y.1 y.2) fun r u => u.trans (congrArg (List.map _) e)
/-- The rounds of the game over ideal channels. -/
abbrev rounds : Rounds G X := ⟨fun _ => sample (unif _), fun π a f x s => pure (s.roundOn π a f x)⟩
theorem fast_sp (c : ℕ) (x : Vals) (p : PostCommit G Unit) : ∀ (s : State G) (l : List (Transcript G × Table G)),
    Leaves (fun r => sp r.1.2 = sp s) (State.fastSettle (rounds.hooks realHooks) c x p s l) := by
  induction p with
  | done b => exact fun _ _ => rfl
  | fail => exact fun _ _ => rfl
  | send m k ih =>
    intro s l; simp only [State.fastSettle]
    rcases ha : s.runs[c]? with _ | a
    · exact rfl
    · simp only [Option.elim]
      refine lv_map (P := fun r : (Vals × State G) × List (Transcript G × Table G) => r.1.2.runs = s.runs) ?_ fun r u => ?_
      · show Leaves _ (_ >>= _)
        refine lv_bind (lv_any _) fun π _ => ?_
        show Leaves _ (ite _ _ _)
        split_ifs
        · exact rfl
        · exact rfl
      · show sp _ = _
        simp only [u]
        exact set_party fun b hb => by rw [ha] at hb; cases hb; rfl
  | ask y k ih =>
    intro s l; simp only [State.fastSettle]
    rcases ha : s.runs[c]? with _ | a
    · exact rfl
    · simp only [Option.elim]
      refine lv_bind (P := fun r : (y.Ans × State G) × List (Transcript G × Table G) => r.1.2.runs = s.runs) (lv_map (serve_runs s a y) fun _ e => e) ?_
      rintro ⟨⟨v, s'⟩, l'⟩ e
      exact leaves_imp (ih v s' l') fun q u => u.trans (congrArg (List.map _) e)
theorem enter_sp (e : Entry G) (s : State G) : Leaves (fun r => sp r.2 = sp s ++ [e.party]) (State.enter realHooks e s) := by
  unfold State.enter
  dsimp only
  split <;> exact lv_bind (lv_any _) fun y _ => leaves_imp (settle_sp _ _ _) fun r u => u.trans (by simp [sp])
theorem settle_wp (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (s : State G) (h : ∀ b ∈ w.runs[c]?, b.party = a.party) :
    Leaves (fun r => wp r.1.2 = wp w ∧ Grown a.party (sp s) (sp r.2)) ((w.settle (mode realHooks fun _ _ _ => pure 0) c a p).run s) := by
  cases p with
  | fail => exact ⟨set_party h, .of_eq rfl⟩
  | ask x k => exact x.elim
  | send m k => exact ⟨set_party h, .of_eq rfl⟩
  | done κ =>
    rw [settle_done]
    have q : wp ({ w with runs := w.runs.set c { a with result := some κ } } : World G) = wp w := set_party h
    rcases hI : a.transcript.sid with _ | I
    · rw [pass_none _ _ (a := { a with result := some κ }) hI]; exact ⟨q, .of_eq rfl⟩
    · rw [pass_eq _ _ (a := { a with result := some κ }) hI, World.firstAt]
      split_ifs
      all_goals
        show Leaves _ (State.enter realHooks _ s >>= _)
        exact lv_bind (enter_sp _ s) fun r u => ⟨q, 1, u⟩
end

/-- The party that a move may give new runs. -/
def mover (o : Owners G) : Move G → Option (Party G)
  | .start j _ => some j | .reply c .. => o.1[c]? | .online (.sign c ..) | .online (.fastSign c ..) => o.2[c]? | _ => none
def After (j : Option (Party G)) (o o' : Owners G) : Prop := j.elim (o' = o) fun j => Grown j o.1 o'.1 ∧ Grown j o.2 o'.2
theorem After.same {j : Option (Party G)} {o o' : Owners G} (h : o' = o) : After j o o' := by
  subst h; cases j; exacts [rfl, ⟨.of_eq rfl, .of_eq rfl⟩]
theorem move_owners (x : Move G) (z : Stand G) : Leaves (fun r => After (mover (owners z) x) (owners z) (owners r.2)) (z.answer (.move x)) := by
  let _ := Bad.of z.fallen
  show Leaves _ (z.move realHooks (mode realHooks fun _ _ _ => pure 0) rounds x)
  match x with
  | .start j t =>
    refine lv_map (P := fun r : (Response G × World G) × State G => Grown j (wp z.w) (wp r.1.2) ∧ Grown j (sp z.s) (sp r.2)) ?_ fun r h => h
    unfold Adaptive.begin
    show Leaves _ (StateT.run (ite _ _ _) z.s)
    split_ifs
    · refine leaves_imp (settle_wp _ _ _ _ _ fun b hb => ?_) fun r h => ⟨⟨1, h.1.trans (by simp [wp])⟩, h.2⟩
      simp at hb; rw [← hb]
    · exact ⟨.of_eq rfl, .of_eq rfl⟩
  | .look => exact rfl
  | .abort c =>
    refine lv_map (P := fun r => wp r.2.1 = wp z.w ∧ r.2.2 = z.s) ?_ fun r h => .same (by simp only [owners, h.1, h.2])
    unfold host; rw [answer_stop]
    refine ⟨?_, rfl⟩
    rcases ha : z.w.runs[c]? with _ | a
    · rfl
    · exact set_party fun b hb => by rw [ha] at hb; cases hb; rfl
  | .online (.ora o) => exact fun _ => rfl
  | .online .look => exact rfl
  | .online (.peek c r) =>
    simp only [Stand.move, host, answer]
    have hs : Leaves (fun q : Step × State G => q.2 = z.s) (State.answer realHooks (.peek c r) z.s) := by
      simp only [State.answer]; split <;> first | exact rfl | exact lv_map (lv_any _) fun _ _ => rfl
    have e : ((fun x => (x, z.w)) <$> (mode realHooks fun x x_1 x_2 => pure 0).online (OnlineMove.peek c r)).run z.s =
        (fun p => ((p.1, z.w), p.2)) <$> State.answer realHooks (.peek c r) z.s := rfl
    rw [e]
    refine lv_map (P := fun q : Step × World G × State G => q.2.1 = z.w ∧ q.2.2 = z.s) (lv_map (lv_map hs fun q u => ⟨rfl, u⟩) fun q u => u) fun q u => .same ?_
    simp only [owners, u.1, u.2]
  | .online (.fastNext c r v) =>
    refine lv_map (P := fun r : (Response G × State G) × List (Transcript G × Table G) => sp r.1.2 = sp z.s) ?_ fun r h => .same (by simp only [owners, h])
    simp only [State.answer]
    rcases ha : z.s.runs[c]? with _ | a <;> rcases z.s.fast.waits.lookup c with _ | k
    all_goals first | exact rfl | skip
    refine leaves_imp (fast_sp _ _ _ _ _) fun q u => u.trans ?_
    exact set_party fun b hb => by rw [ha] at hb; cases hb; rfl
  | .online (.fastSign c ts msg v) =>
    refine lv_map (P := fun r : ((Response G × List (Party G × Task G × ℕ)) × State G) × List (Transcript G × Table G) =>
      After (sp z.s)[c]? (owners z) (wp z.w, sp r.1.2)) ?_ fun r h => h
    unfold State.openFour
    rcases ha : z.s.runs[c]? with _ | a
    · exact .same rfl
    dsimp only
    rcases a.result with _ | _ | pool
    · exact .same rfl
    · exact .same rfl
    dsimp only
    split_ifs
    · refine lv_map (fast_sp _ _ _ _ _) fun r u => ?_
      rw [show (sp z.s)[c]? = some a.party by simp [sp, ha]]
      refine ⟨.of_eq rfl, 1, u.trans ?_⟩
      simp only [sp, List.map_append, owners]
      rw [set_party fun b hb => by rw [ha] at hb; cases hb; rfl]; rfl
    · exact .same rfl
  | .online (.next c r p) =>
    refine lv_map (P := fun r => r.2.1 = z.w ∧ sp r.2.2 = sp z.s) ?_ fun r h => .same (by simp only [owners, h.1, h.2])
    refine lv_map (P := fun r => r.1.2 = z.w ∧ sp r.2 = sp z.s) ?_ fun r h => h
    refine lv_map (p := State.answer realHooks (.next c r p) z.s) (P := fun r => sp r.2 = sp z.s) ?_ fun r h => ⟨rfl, h⟩
    simp only [State.answer]
    rcases ha : z.s.runs[c]? with _ | a
    · exact rfl
    dsimp only
    have q : (z.s.runs.set c { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }).map (·.party) = sp z.s :=
      set_party fun b hb => by rw [ha] at hb; cases hb; rfl
    rcases a.take z.s.tags (fun _ => False) r p with _ | y | y
    · exact rfl
    · exact q
    · exact leaves_imp (settle_sp _ _ _) fun r u => u.trans q
  | .online (.sign c ts msg) =>
    refine lv_map (P := fun r : (Response G × List (Party G × Task G × ℕ)) × State G => After (sp z.s)[c]? (owners z) (wp z.w, sp r.2)) ?_ fun r h => h
    unfold State.open
    rcases ha : z.s.runs[c]? with _ | a
    · exact .same rfl
    dsimp only
    rcases a.result with _ | _ | pool
    · exact .same rfl
    · exact .same rfl
    dsimp only
    split_ifs
    · refine lv_map (settle_sp _ _ _) fun r u => ?_
      rw [show (sp z.s)[c]? = some a.party by simp [sp, ha]]
      refine ⟨.of_eq rfl, 1, u.trans ?_⟩
      simp only [sp, List.map_append, owners]
      rw [set_party fun b hb => by rw [ha] at hb; cases hb; rfl]; rfl
    · exact .same rfl
  | .reply c r p =>
    refine lv_map (P := fun r : Response G × GameState G => After (wp z.w)[c]? (owners z) (wp r.2.1, sp r.2.2)) ?_ fun r h => h
    unfold host
    refine lv_map (P := fun r : (Response G × World G) × State G => After (wp z.w)[c]? (owners z) (wp r.1.2, sp r.2)) ?_ fun r h => h
    rcases hy : z.w.hears c r (z.names c p) with _ | y
    · rw [answer_reply_none _ _ _ hy]; exact .same rfl
    rcases ha : z.w.runs[c]? with _ | a
    · simp [World.hears, ha] at hy
    rcases y with y | y
    · rw [answer_reply_word _ _ _ ha hy]
      exact .same (Prod.ext (set_party fun b hb => by rw [ha] at hb; cases hb; rfl) rfl)
    rw [answer_reply _ _ _ ha hy, show (wp z.w)[c]? = some a.party by simp [wp, ha]]
    refine lv_bind (p := (World.drawn _ z.w _ : StateT (State G) X _) z.s) (P := fun r : World G × State G => r.1.runs = z.w.runs ∧ r.2 = z.s) ?_ fun w₁ h₁ => ?_
    · unfold World.drawn
      rcases Transcript.sid (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G) with _ | I
      · exact ⟨rfl, rfl⟩
      · dsimp only
        split_ifs
        · exact ⟨rfl, rfl⟩
        · exact fun _ => ⟨rfl, rfl⟩
    · refine lv_bind (p := (ite _ _ _ : StateT (State G) X _) w₁.2) (P := fun r : (ℕ → Pair) × State G => r.2 = z.s) ?_ fun v h₂ => ?_
      · split_ifs
        · exact lv_map (lv_any _) fun _ _ => h₁.2
        · exact h₁.2
      · refine leaves_imp (settle_wp w₁.1 c (heard a r _ v.1) y v.2 fun b hb => ?_) fun r u => ⟨.of_eq (u.1.trans (congrArg (List.map _) h₁.1)), by have := u.2; rwa [h₂] at this⟩
        rw [h₁.1, ha] at hb; cases hb; rfl
theorem owners_without (z : Stand G) (j : Party G) : owners (z.without j) = owners z := by
  simp only [owners, Stand.without, wp, sp, List.map_map]
  refine Prod.ext rfl (List.map_congr_left fun a _ => ?_)
  simp only [comp]; split_ifs <;> rfl
theorem filter_at {δ ε : Type} (f : δ → Party G) (v : δ → ε) (j : Party G) (l : List δ) (e : ℕ) :
    (if (l.map f)[e]? = some j then ((l.filter (f · = j)).map v)[((l.map f).take e).count j]? else none) = (l[e]?.filter (f · = j)).map v := by
  induction l generalizing e with
  | nil => simp
  | cons a l ih =>
    cases e with
    | zero => by_cases c : f a = j <;> simp [c, Option.filter]
    | succ e =>
      have := ih e
      by_cases c : f a = j
      · simpa [c] using this
      · simpa [c, List.count_cons] using this
theorem heldOf_eq (z : Stand G) (j : Party G) : heldOf (owners z) j (z.history j) = held z j := by
  unfold heldOf held
  dsimp only
  congr 1 <;> funext e
  · refine (congrArg (Option.elim · _ _) (filter_at (·.party) (·.own) j z.w.runs e)).trans ?_
    cases z.w.runs[e]?.filter (·.party = j) <;> rfl
  · refine (congrArg (Option.elim · _ _) (filter_at (·.party) (·.own) j z.s.runs e)).trans ?_
    cases z.s.runs[e]?.filter (·.party = j) <;> rfl
theorem passOn_eq (x : Move G) (z : Stand G) : (passOn x (mover (owners z) x) (owners z)).serve Stand.answer z =
    (fun r => ((r.1, owners r.2), r.2)) <$> z.answer (.move x) := by
  refine bind_leaves (move_owners x z) fun r h => ?_
  rcases hm : mover (owners z) x with _ | j <;> rw [hm] at h
  · exact congrArg (fun o => Prog.ret ((r.1, o), r.2)) h.symm
  · refine congrArg (fun o => Prog.ret ((r.1, o), r.2)) (Prod.ext ?_ ?_)
    · simpa [owners] using h.1.pad
    · simpa [owners] using h.2.pad
theorem pass_serve (x : StepCall G) (z : Stand G) : (x.pass (owners z)).serve Stand.answer z = (fun r => ((r.1, owners r.2), r.2)) <$> stepI x z := by
  cases x with
  | move x =>
    refine Eq.trans (congrArg (fun j => (passOn x j (owners z)).serve Stand.answer z) ?_) (passOn_eq x z)
    rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> rfl
  | reply c r p d v => exact passOn_eq (.reply c r p) z
  | next c r p => exact passOn_eq (.online (.next c r p)) z
  | fastSign c ts msg x => exact passOn_eq (.online (.fastSign c ts msg x)) z
  | fastNext c r x => exact passOn_eq (.online (.fastNext c r x)) z
  | sends c y => rfl
  | fall j =>
    show Prog.ret _ = Prog.ret _
    split_ifs
    · simp only [Option.elim, heldOf_eq, owners_without]
    · rfl
end MoulinHelped.Adaptive.OnBytes.Linking.Step
