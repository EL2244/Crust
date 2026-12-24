import MoulinHelped.Adaptive.Witness.Cover
import MoulinHelped.Adaptive.Witness.SameGame
import MoulinHelped.Adaptive.Witness.Tie.Top
/-! # The guard keeps true books -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β γ : Type}

def book (y : GameState G) : Book G := ⟨heads y.1, (tops y.2).1, (tops y.2).2⟩
variable [Bad]
theorem tops_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : Leaves (fun r => tops r.2 = tops s) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done b =>
    refine Prod.ext (List.ext_getElem? fun i => ?_) rfl
    simp only [tops, List.getElem?_map, List.getElem?_modify]
    cases s.runs[i]? <;> simp only [Option.map_none, Option.map_some, Functor.map]
    split <;> rfl
  | fail => rfl
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => rfl
    | some a => exact Prod.ext (tops_set ha (by simp only [ha, Option.getD_some]; rfl)) rfl
  | ask x k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => rfl
    | some a =>
      refine leaves_bind (P := fun r : _ × State G => tops r.2 = tops s) (fun r h => h ▸ ih _ _) ?_
      cases x with
      | store key sh => rfl
      | report key => rfl
      | _ => simp only [realHooks, id, State.serve]; exact leaves_map (fun _ _ => by rfl) (leaves_any _)
section
omit [Bad]
/-- The runs after the commit point stay, or gain the head y. -/
def Grows (y : Party G × Task G) (p : State G → X (β × State G)) : Prop :=
  ∀ s, Leaves (fun r => tops r.2 = tops s ∨ tops r.2 = ((tops s).1 ++ [y], (tops s).2)) (p s)
def Stays (p : State G → X (β × State G)) (Q : β → Prop) : Prop := ∀ s, Leaves (fun r => Q r.1 ∧ r.2 = s) (p s)
theorem Stays.bind {y} {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {Q} (hp : Stays p Q) (hf : ∀ b, Q b → Grows y (f b)) : Grows y (p >>= f) :=
  fun s => leaves_bind (fun _ h => h.2 ▸ hf _ h.1 _) (hp s)
theorem Grows.map {y} {p : StateT (State G) X β} (f : β → γ) (hp : Grows y p) : Grows y (f <$> p) :=
  fun s => leaves_bind (fun _ h => h) (hp s)
theorem Grows.pure {y} (a : β) : Grows y (pure a : StateT (State G) X β) := fun _ => .inl rfl
end
theorem grows_enter (e : Entry G) {y} (h : (e.party, e.transcript.task) = y) : Grows y ((real (G := G)).enter e) := fun s => by
  subst h
  show Leaves _ (State.enter realHooks e s)
  simp only [State.enter]
  split <;> exact leaves_bind (fun _ _ => leaves_mono (fun _ h => .inr (h.trans (by simp [tops]))) (tops_settle _ _ _)) (leaves_any _)
omit [Bad] in
theorem task_after (d : Transcript G) : d.afterCommit.task = d.task.afterCommit := by
  unfold Transcript.afterCommit
  split
  · rename_i h
    rcases d with ⟨_ | ⟨S, key, K, _ | k, w, b⟩ | _, _⟩ <;> first | rfl | exact absurd h (Nat.succ_ne_zero _)
  · rfl
theorem grows_pre (w : World G) (c) (a : PrepRun G) (p : PreCommit G (PrepResult G)) {y}
    (h : (a.party, a.transcript.task.afterCommit) = y) : Grows y (World.settle w real c a p) := by
  subst h
  cases p with
  | send s k => exact .pure _
  | fail => exact .pure _
  | ask x k => exact x.elim
  | done κ =>
    simp only [World.settle, World.commit]
    cases a.transcript.sid with
    | none => exact .pure _
    | some I =>
      simp only [Option.elim]
      rw [← task_after]
      split <;> exact Stays.bind (Q := fun _ => True) (fun _ => ⟨trivial, rfl⟩) fun w _ => .map _ (grows_enter _ rfl)
theorem grows_reply (w : World G) (c r p) (s : State G) : Leaves (fun y => tops y.2 = tops s ∨ ∃ a ∈ w.runs[c]?,
    tops y.2 = ((tops s).1 ++ [(a.party, a.transcript.task.afterCommit)], (tops s).2)) (answer Task.plan real (.reply c r p) w s) := by
  cases ha : w.runs[c]? with
  | none => simp only [answer, ha]; exact .inl rfl
  | some a =>
    refine leaves_mono (fun _ h => h.imp id fun e => ⟨a, rfl, e⟩) ((?_ : Grows (a.party, a.transcript.task.afterCommit) _) s)
    simp only [answer, ha]
    have tab (w' : World G) (f : Table G → World G) : Stays (f <$> (real (G := G)).table w') fun _ => True :=
      fun s => by
        show Leaves _ ((real (G := G)).table w' s >>= _)
        refine leaves_bind (P := fun r : _ × State G => r.2 = s) (fun _ h => ?_) (leaves_map (fun _ _ => by rfl) (leaves_any _))
        exact ⟨trivial, h⟩
    have dith (w' : World G) (b) : Stays ((real (G := G)).dither w' b) fun _ => True := fun s => leaves_map (fun _ _ => ⟨trivial, rfl⟩) (leaves_any _)
    have same {β} (b : β) : Stays (pure b : StateT (State G) X β) fun _ => True := fun _ => ⟨trivial, rfl⟩
    repeat' split
    all_goals first | exact .pure _ | skip
    all_goals
      refine Stays.bind (Q := fun _ => True) (by first | exact same _ | exact tab _ _) fun w' _ => ?_
      exact Stays.bind (Q := fun _ => True) (by first | exact same _ | exact dith _ _) fun _ _ => grows_pre _ _ _ _ rfl
theorem tops_next (c r p) (s : State G) : Leaves (fun y => tops y.2 = tops s) (State.answer realHooks (.next c r p) s) := by
  simp only [State.answer]
  split
  · rename_i a ha
    split
    · rename_i y _
      cases y with
      | inl y => exact Prod.ext (tops_set ha rfl) rfl
      | inr y => exact leaves_mono (fun _ h => h.trans (Prod.ext (tops_set ha rfl) rfl)) (tops_settle _ _ _)
    · rfl
  · rfl
theorem settle_both (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    Leaves (fun r => tops r.2 = tops s ∧ (Good s → Good r.2)) (State.settle realHooks c p s) := by
  by_cases h : Good s
  · exact leaves_mono (fun _ u => ⟨u.1, fun _ => u.2.2⟩) (leaves_and (tops_settle c p s) (kept_settle c p s h))
  · exact leaves_mono (fun _ u => ⟨u, fun k => absurd k h⟩) (tops_settle c p s)
theorem tops_sign (c ts msg) (s : State G) : Leaves (fun y => (y.2 = s ∨ ∃ a ∈ s.runs[c]?, tops y.2 = ((tops s).1 ++ [(a.party, a.transcript.task)],
    s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0)) ∧ (Good s → Good y.2)) (State.answer realHooks (.sign c ts msg) s) := by
  simp only [State.answer]
  split
  · rename_i a ha
    split
    · generalize hm : (if a.transcript.task.IsSpender a.party then ts.length else 0) = m
      split
      · refine leaves_mono (fun _ u => ⟨.inr ⟨a, ha, Eq.trans u.1 (Prod.ext ?_ (by rw [hm]; rfl))⟩, fun hs => u.2 ?_⟩) (settle_both _ _ _)
        · exact (List.map_append ..).trans (congrArg (· ++ _) (tops_set ha rfl))
        · have h := hs.1 a (List.mem_of_getElem? ha)
          exact Good.add (s := { s with runs := s.runs.set c _, attemptsSpent := _ }) ⟨hs.set (by exact h), hs.2⟩ (by exact h)
      · exact ⟨.inl rfl, id⟩
    · exact ⟨.inl rfl, id⟩
  · exact ⟨.inl rfl, id⟩
/-- All runs and shares belong to honest parties. -/
def Fair (y : GameState G) : Prop := (∀ a ∈ heads y.1, a.1 ∉ G.corrupt) ∧ Good y.2
theorem start_does (j : Party G) (t) (y : GameState G) : ∃ r w, host real (.start j t) y = pure (r, w, y.2) ∧ (w = y.1 ∨ heads w = heads y.1 ++ [(j, t)] ∧ j ∉ G.corrupt ∧ t.Ok ∧
    (t.IsLeader j → (heads y.1).countP (fun y => y.2.IsLeader y.1 ∧ y.2.cap.1 = t.cap.1) < t.cap.2)) := by
  by_cases h : t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ y.1.runs.length < G.maxRuns ∧ (y.2.share t j).isSome = true ∧
      (t.IsLeader j → y.1.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
  · refine ⟨_, _, congrArg (_ <$> StateT.run · _) (if_pos h), .inr ⟨?_, (mem_sdiff.1 h.2.1).2, h.1, count_heads y.1 t ▸ h.2.2.2.2⟩⟩
    simp [heads, Run.send]
  · exact ⟨.quiet, _, congrArg (_ <$> StateT.run · _) (if_neg h), .inl rfl⟩
theorem online_does (x : OnlineMove G) (y : GameState G) : host real (.online x) y = (fun r => (r.1, y.1, r.2)) <$> State.answer realHooks x y.2 := by
  show _ <$> ((fun r : _ × State G => ((r.1, y.1), r.2)) <$> State.answer realHooks x y.2) = _
  rw [Functor.map_map]
theorem fair_runs {y : GameState G} (h : Fair y) : ∀ a ∈ y.1.runs, a.party ∉ G.corrupt := fun _ ha => h.1 _ (List.mem_map_of_mem ha)
theorem fair_host (x : Move G) (y : GameState G) (h : Fair y) : Leaves (fun r => Fair r.2) (host real x y) := by
  cases x with
  | look => exact h
  | abort c =>
    simp only [host, answer]
    split
    · rename_i a ha; exact ⟨heads_stop ha ▸ h.1, h.2⟩
    · exact h
  | reply c r p => exact leaves_map (fun _ u => ⟨u.1 ▸ h.1, u.2⟩) (kept_reply _ c r p (fair_runs h) _ h.2)
  | start j t =>
    obtain ⟨r, w, e, rfl | ⟨u, hj, -⟩⟩ := start_does j t y <;> rw [e]
    · exact h
    · exact ⟨fun a ha => (List.mem_append.1 (u ▸ ha)).elim (h.1 a) fun v => List.mem_singleton.1 v ▸ hj, h.2⟩
  | online x =>
    rw [online_does]
    cases x with
    | ora o => exact fun _ => h
    | look => exact h
    | next c r p => exact leaves_map (fun _ u => ⟨h.1, u.2⟩) (kept_next c r p _ h.2)
    | sign c ts msg => exact leaves_map (fun _ u => ⟨h.1, u.2 h.2⟩) (tops_sign c ts msg _)
    | fastSign c ts msg x => exact leaves_map (fun _ u => ⟨h.1, u.2 h.2⟩) (tops_three mild_real c ts msg x _)
    | fastNext c r x => exact leaves_map (fun _ u => ⟨h.1, u.2 h.2⟩) (tops_reply mild_real c r x _)
    | peek c r => rw [peek_does, Functor.map_map]; exact leaves_map (fun _ _ => by exact h) (leaves_any _)
theorem heads_reply (c r p) (y : GameState G) (h : Fair y) : Leaves (fun u => u.2.1.runs.length = y.1.runs.length ∧ heads u.2.1 = heads y.1 ∧ (tops u.2.2 = tops y.2 ∨
    ∃ a ∈ y.1.runs[c]?, tops u.2.2 = ((tops y.2).1 ++ [(a.party, a.transcript.task.afterCommit)], (tops y.2).2))) (host real (.reply c r p) y) :=
  leaves_map (fun _ u => ⟨by simpa [heads] using congrArg List.length u.1.1, u.1.1, u.2⟩) (leaves_and (kept_reply _ c r p (fair_runs h) _ h.2) (grows_reply _ c r p _))
theorem look_online (y : GameState G) : ∃ n : (Move.online (G := G) .look).Reply, host real (.online .look) y = pure (n, y) ∧ n.2.1.length = (tops y.2).1.length :=
  ⟨_, rfl, by simp [tops]⟩
/-- The guard gives the reply of the game and keeps true books. -/
theorem guard_step (x : Move G) (y : GameState G) (h : Fair y) :
    (guard x (book y)).serve (host real) y = (fun r => ((r.1, book r.2), r.2)) <$> host real x y := by
  have pass (x : Move G) (l : Leaves (fun r => book r.2 = book y) (host real x y)) :
      ((·, book y) <$> call x : Prog _ Move.Reply _).serve (host real) y = (fun r => ((r.1, book r.2), r.2)) <$> host real x y :=
    bind_congr_leaves (fun r (e : book r.2 = book y) => by rw [← e]; rfl) l
  cases x with
  | look => rfl
  | abort c =>
    refine pass _ ?_
    simp only [host, answer]
    split
    · rename_i a ha; exact congrArg (Book.mk · _ _) (heads_stop ha)
    · rfl
  | start j t =>
    obtain ⟨r, w, e, u⟩ := start_does j t y
    simp only [guard]
    split
    · rename_i v
      have : host real (.start j t) y = pure (.quiet, y) := congrArg (_ <$> StateT.run · _) (if_neg fun k => (k.2.2.2.2 v.1).not_ge (count_heads y.1 t ▸ v.2))
      rw [this]; rfl
    · show host real (.start j t) y >>= _ = _
      rw [e]
      show Prog.ret ((r, ite (w.runs.length = (heads y.1).length) _ _), _) = Prog.ret ((r, book (w, y.2)), _)
      obtain rfl | ⟨u, -⟩ := u
      · rw [if_pos (by simp [heads])]
      · rw [if_neg (by have := congrArg List.length u; simp [heads] at this ⊢; omega)]
        simp only [book, u]
  | reply c r p =>
    refine bind_congr_leaves (fun u v => ?_) (heads_reply c r p y h)
    obtain ⟨n, e, l⟩ := look_online u.2
    show (host real (.online .look) u.2 >>= _) = _
    rw [e]
    show Prog.ret ((u.1, ite (n.2.1.length = (tops y.2).1.length) _ _), _) = Prog.ret ((u.1, book u.2), _)
    obtain k | ⟨a, ha, k⟩ := v.2.2
    · rw [if_pos (by rw [l, k])]; simp only [book, v.2.1, k]
    · rw [if_neg (by rw [l, k]; simp)]
      simp only [book, v.2.1, k]
      simp only [heads, List.getElem?_map, show y.1.runs[c]? = some a from ha, Option.map_some, Option.toList_some]
  | online x =>
    cases x with
    | ora o => rfl
    | look => rfl
    | next c r p => exact pass _ (by rw [online_does]; exact leaves_map (fun _ u => by simp only [book, u]) (tops_next c r p _))
    | sign c ts msg =>
      simp only [guard]
      split
      · rename_i v
        have : State.answer realHooks (.sign c ts msg) y.2 = pure (.quiet, y.2) := by
          simp only [State.answer]
          split
          · rename_i a ha
            split
            · exact if_neg fun k => v.not_ge (by simpa [book, tops, ha] using k.2.2.2)
            · rfl
          · rfl
        rw [online_does, this]; rfl
      · show host real (.online (.sign c ts msg)) y >>= _ = _
        rw [online_does, bind_map_left, Functor.map_map]
        refine bind_congr_leaves (fun u v => ?_) (tops_sign c ts msg y.2)
        obtain ⟨n, e, l⟩ := look_online (y.1, u.2)
        show (host real (.online .look) (y.1, u.2) >>= _) = _
        rw [e]
        show Prog.ret ((u.1, ite (n.2.1.length = (tops y.2).1.length) _ _), _) = Prog.ret ((u.1, book (y.1, u.2)), _)
        obtain k | ⟨a, ha, k⟩ := v.1
        · rw [if_pos (by rw [l, k]), k]
        · rw [if_neg (by rw [l, k]; simp)]
          simp only [book, k]
          simp [tops, show y.2.runs[c]? = some a from ha]
    | fastNext c r x => exact pass _ (by rw [online_does]; exact leaves_map (fun _ u => by simp only [book, u.1]) (tops_reply mild_real c r x _))
    | peek c r => exact pass _ (by rw [online_does, peek_does, Functor.map_map]; exact leaves_map (fun _ _ => by rfl) (leaves_any _))
    | fastSign c ts msg x =>
      simp only [guard]
      split
      · rename_i v
        have : State.answer realHooks (.fastSign c ts msg x) y.2 = pure (.quiet, y.2) := by
          simp only [State.answer]
          split
          · rename_i a ha
            split
            · exact if_neg fun k => v.not_ge (by simpa [book, tops, ha] using k.2.2.2.1)
            · rfl
          · rfl
        rw [online_does, this]; rfl
      · show host real (.online (.fastSign c ts msg x)) y >>= _ = _
        rw [online_does, bind_map_left, Functor.map_map]
        refine bind_congr_leaves (fun u v => ?_) (tops_three mild_real c ts msg x y.2)
        obtain ⟨n, e, l⟩ := look_online (y.1, u.2)
        show (host real (.online .look) (y.1, u.2) >>= _) = _
        rw [e]
        show Prog.ret ((u.1, ite (n.2.1.length = (tops y.2).1.length) _ _), _) = Prog.ret ((u.1, book (y.1, u.2)), _)
        obtain k | ⟨a, ha, k, -⟩ := v.1
        · rw [if_pos (by rw [l, k]), k]
        · rw [if_neg (by rw [l, k]; simp)]
          simp only [book, k]
          simp [tops, show y.2.runs[c]? = some a from ha]
theorem plain_bind {f : α → Prog (Move G) Move.Reply β} : ∀ {p : Prog (Move G) Move.Reply α} {y}, PlainOn p y →
    Leaves (fun r => PlainOn (f r.1) r.2) (p.serve (host real) y) → PlainOn (p >>= f) y
  | .ret _, _, _, l => l
  | .draw _ _, _, h, l => fun b => plain_bind (h b) (l b)
  | .ask x k, y, h, l => ⟨h.1, by
    have : ∀ {q : X (x.Reply × GameState G)}, Leaves (fun r => PlainOn (k r.1) r.2) q →
        Leaves (fun r => PlainOn (f r.1) r.2) (q >>= fun r => (k r.1).serve (host real) r.2) → Leaves (fun r => PlainOn (k r.1 >>= f) r.2) q := by
      intro q; induction q with
      | ret a => exact fun u v => plain_bind u v
      | draw _ _ ih => exact fun u v b => ih b (u b) (v b)
      | ask _ _ ih => exact fun u v b => ih b (u b) (v b)
    exact this h.2 l⟩
theorem plain_guard (x : Move G) (y : GameState G) (hx : (∃ c r p, x = .reply c r p) → Plain y x) : PlainOn (guard x (book y)) y := by
  cases x with
  | look => exact ⟨trivial, trivial⟩
  | abort c => exact ⟨trivial, leaves_any _⟩
  | reply c r p => exact ⟨hx ⟨_, _, _, rfl⟩, leaves_mono (fun _ _ => ⟨trivial, trivial⟩) (leaves_any _)⟩
  | start j t =>
    simp only [guard]
    split
    · trivial
    · rename_i v
      exact ⟨fun l => count_heads y.1 t ▸ not_le.1 fun k => v ⟨l, k⟩, leaves_mono (fun _ _ => ⟨trivial, trivial⟩) (leaves_any _)⟩
  | online x =>
    cases x with
    | ora o => exact ⟨trivial, leaves_any _⟩
    | look => exact ⟨trivial, trivial⟩
    | next c r p => exact ⟨trivial, leaves_any _⟩
    | sign c ts msg =>
      simp only [guard]
      split
      · trivial
      · rename_i v
        exact ⟨fun a ha => by simpa [book, tops, show y.2.runs[c]? = some a from ha] using v, leaves_mono (fun _ _ => ⟨trivial, trivial⟩) (leaves_any _)⟩
    | fastNext c r x => exact ⟨trivial, leaves_any _⟩
    | peek c r => exact ⟨trivial, leaves_any _⟩
    | fastSign c ts msg x =>
      simp only [guard]
      split
      · trivial
      · rename_i v
        exact ⟨fun a ha => by simpa [book, tops, show y.2.runs[c]? = some a from ha] using v, leaves_mono (fun _ _ => ⟨trivial, trivial⟩) (leaves_any _)⟩
theorem guard_serve : ∀ (A : Prog (Move G) Move.Reply α) (y : GameState G), Fair y →
    (A.serve guard (book y)).serve (host real) y = (fun r => ((r.1, book r.2), r.2)) <$> A.serve (host real) y
  | .ret _, _, _ => rfl
  | .draw p k, y, h => congrArg (Prog.draw p) (funext fun b => guard_serve (k b) y h)
  | .ask x k, y, h => by
    show (guard x (book y) >>= _).serve _ _ = _ <$> (host real x y >>= _)
    rw [Up.serve_bind, guard_step x y h, bind_map_left, _root_.map_bind]
    exact bind_congr_leaves (fun r u => guard_serve (k r.1) r.2 u) (fair_host x y h)
theorem plain_guarded : ∀ (A : Prog (Move G) Move.Reply α) (y : GameState G), Fair y → NamesCorrupt A y → PlainOn (A.serve guard (book y)) y
  | .ret _, _, _, _ => trivial
  | .draw _ k, y, h, n => fun b => plain_guarded (k b) y h (n b)
  | .ask x k, y, h, n => plain_bind (plain_guard x y n.1) (by
    rw [guard_step x y h]
    exact leaves_map (fun r u => plain_guarded (k r.1) r.2 u.1 u.2) (leaves_and (fair_host x y h) n.2))
section
omit [Bad]
variable {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_mono : ∀ {p : Prog Q R α} {n m}, Law.Calls o p n → n ≤ m → Law.Calls o p m
  | .ret _, _, _, _, _ => trivial
  | .draw _ _, _, _, h, l => fun b u => calls_mono (h b u) l
  | .ask _ _, _, _, h, l => ⟨h.1.trans l, fun r => calls_mono (h.2 r) (by omega)⟩
theorem calls_bind {f : α → Prog Q R β} {m} (hf : ∀ a, Law.Calls o (f a) m) : ∀ {p : Prog Q R α} {n}, Law.Calls o p n → Law.Calls o (p >>= f) (n + m)
  | .ret a, _, _ => calls_mono (hf a) (by omega)
  | .draw _ _, _, h => fun b u => calls_bind hf (h b u)
  | .ask _ _, _, h => ⟨h.1.trans (by omega), fun r => calls_mono (calls_bind hf (h.2 r)) (by have := h.1; omega)⟩
theorem calls_map (f : α → β) {p : Prog Q R α} {n} (h : Law.Calls o p n) : Law.Calls o (f <$> p) n :=
  calls_bind (f := fun a => pure (f a)) (m := 0) (fun _ => trivial) h
theorem calls_call (x : Q) : Law.Calls o (call x : Prog Q R (R x)) (o x).toNat := ⟨le_rfl, fun _ => trivial⟩
theorem calls_serve {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (c : ℕ) (hh : ∀ x s, Law.Calls o' (h x s) (c * (o x).toNat)) :
    ∀ {p : Prog Q R α} {n} s, Law.Calls o p n → Law.Calls o' (p.serve h s) (c * n)
  | .ret _, _, _, _ => trivial
  | .draw _ _, _, s, u => fun b v => calls_serve c hh s (u b v)
  | .ask x k, _, s, u => calls_mono (calls_bind (f := fun r : R x × σ => (k r.1).serve h r.2) (fun r : R x × σ => calls_serve c hh r.2 (u.2 r.1)) (hh x s)) (by rw [← mul_add, Nat.add_sub_cancel' u.1])
theorem calls_via {h : (x : Q) → Prog Q' R' (R x)} (hh : ∀ x, Law.Calls o' (h x) (o x).toNat) :
    ∀ {p : Prog Q R α} {n}, Law.Calls o p n → Law.Calls o' (p.via h) n
  | .ret _, _, _ => trivial
  | .draw _ _, _, u => fun b v => calls_via hh (u b v)
  | .ask x _, _, u => calls_mono (calls_bind (fun r => calls_via hh (u.2 r)) (hh x)) (by rw [Nat.add_sub_cancel' u.1])
theorem calls_falls {o : Act G → Bool} {c : ℕ} (h : ∀ j, (o (.fall j)).toNat ≤ c) : ∀ l : List (Party G), Law.Calls o (fallAll l) (l.length * c)
  | [] => trivial
  | j :: l => by
    rw [fallAll_cons]
    exact ⟨(h j).trans (by simp [Nat.succ_mul]), fun _ => calls_mono (calls_map _ (calls_falls h l))
      (by have := h j; simp only [List.length_cons, Nat.succ_mul]; omega)⟩
end
theorem guard_ora (x : Move G) (b : Book G) : Law.Calls Move.isOra (guard x b) (1 * (x.isOra).toNat) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [guard] <;> (try split) <;> simp [Law.Calls, call, bind, Prog.bind, pure, Functor.map, Move.isOra]
theorem guard_sends (x : Move G) (b : Book G) : Law.Calls (!Move.isOra ·) (guard x b) (2 * (!x.isOra).toNat) := by
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp only [guard] <;> (try split) <;> simp [Law.Calls, call, bind, Prog.bind, pure, Functor.map, Move.isOra]
theorem fair_init : Fair (G := G) .init := ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil⟩
theorem guarded_chance (last : α → State G → X Bool) (A : Adversary G α) : (game last).chance (guarded A) = (game last).chance A := by
  rw [Hop.chance_eq, Hop.chance_eq]
  refine congrArg (fun p => (lazy Ora.law p (fun _ => none) true).toReal) ?_
  simp only [Game.play, game, Game.on, Hop.raise_lower, Hop.play, guarded]
  show (((A ()).serve guard (book .init) >>= _).serve (host real) .init >>= _) = ((A ()).serve (host real) .init >>= _)
  rw [Up.serve_bind, guard_serve _ _ fair_init, LawfulMonad.bind_assoc, bind_map_left]
  rfl
omit [Bad] in
theorem tie_after (C : Finset (Party G)) (post : Win → Bool → Bool) (onMu : Bool) (A : MoulinHelped.Adversary (G.static C) MoulinHelped.Win) : letI := Bad.of C
    (game fun o s => post o <$> adversaryWins onMu o s).chance (upAdversary A) =
      (MoulinHelped.game fun o s => post o.up <$> MoulinHelped.adversaryWins onMu o s).chance A := by
  let _ := Bad.of C
  have h : Like id ((MoulinHelped.game fun o s => post o.up <$> MoulinHelped.adversaryWins onMu o s).play A)
      ((game fun o s => post o <$> adversaryWins onMu o s).play (upAdversary A)) := by
    simp only [Game.play, game, MoulinHelped.game, Game.on, Hop.raise_lower, Hop.play]
    exact (like_serve (corrupt_copy C) MoulinHelped.Win.up (A ()) MoulinHelped.GameState.init).bind fun r => by
      rw [show adversaryWins onMu _ (upGame r.2).2 = _ from tie_wins onMu r.1 r.2.2]; exact .refl _
  rw [Hop.chance_eq, Hop.chance_eq]
  exact congrArg (fun p : PMF Bool => (p true).toReal) ((h.lazy Ora.law _).trans (PMF.map_id _))
omit [Bad] in
theorem ok_iff (G : Setup) (C : Finset (Party G)) : (G.static C).Ok ↔ G.Fit ∧ G.Bears C :=
  ⟨fun h => ⟨(tie_ok (C := ∅)).2 ⟨h.1, fun ρ => ⟨(h.2 ρ).1, by simp, (h.2 ρ).2.2⟩⟩, fun ρ => (h.2 ρ).2.1⟩,
    fun h => ⟨h.1.1, fun ρ => ⟨(h.1.2 ρ).1, h.2 ρ, (h.1.2 ρ).2.2⟩⟩⟩
omit [Bad] in
theorem covers_static : CoversStatic := by
  refine ⟨ok_iff, fun G l A hn hb => ?_⟩
  let _ := Bad.of l.toFinset
  refine ⟨fun u all onMu => ?_, fun n M hc hs => ⟨fun _ => ?_, fun _ => ?_⟩⟩
  · have p : PlainOn (guarded (upAdversary A) ()) GameState.init := plain_bind (plain_guarded _ _ fair_init u) (leaves_any _)
    refine ⟨by rw [same_game G l _ onMu hn hb p, guarded_chance]; exact (copy_is_static.2 G l.toFinset).2.2 onMu A, ?_⟩
    refine (same_after (fun o q => (· && decide (o.Stock all)) <$> q) l _ onMu hn hb p).trans ((guarded_chance _ _).trans
      ((tie_after _ (fun o b => b && decide (o.Stock all)) onMu A).trans (congrArg (fun v => (MoulinHelped.game v).chance A) ?_)))
    funext o s
    cases o <;> rfl
  · have up : Law.Calls Move.isOra (upAdversary A ()) n := calls_map _ (calls_via (fun x => calls_map _ (calls_mono (calls_call x.up)
      (by rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact le_rfl))) (hc ()))
    exact calls_mono (calls_bind (fun _ => calls_via (o := Move.isOra) (o' := Act.isOra) (fun x => calls_call (Act.move x))
      (calls_map _ (calls_serve 1 guard_ora _ up))) (calls_falls (c := 0) (fun _ => le_rfl) l)) (by omega)
  · have up : Law.Calls (!Move.isOra ·) (upAdversary A ()) M := calls_map _ (calls_via (fun x => calls_map _ (calls_mono (calls_call x.up)
      (by rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> exact le_rfl))) (hs ()))
    exact calls_mono (calls_bind (fun _ => calls_via (o := (!Move.isOra ·)) (o' := (!Act.isOra ·)) (fun x => calls_call (Act.move x))
      (calls_map _ (calls_serve 2 guard_sends _ up))) (calls_falls (c := 1) (fun _ => le_rfl) l)) (by omega)
theorem valid_host (x : Move G) (y : GameState G) (h : Fair y) (v : ∀ a ∈ heads y.1, a.2.Ok) : Leaves (fun r => ∀ a ∈ heads r.2.1, a.2.Ok) (host real x y) := by
  cases x with
  | look => exact v
  | abort c =>
    simp only [host, answer]
    split
    · rename_i a ha; exact fun b hb => v b (heads_stop ha ▸ hb)
    · exact v
  | reply c r p => exact leaves_mono (fun _ u => u.2.1 ▸ v) (heads_reply c r p y h)
  | start j t =>
    obtain ⟨r, w, e, rfl | ⟨u, -, ok, -⟩⟩ := start_does j t y <;> rw [e]
    · exact v
    · exact fun a ha => (List.mem_append.1 (u ▸ ha)).elim (v a) fun k => List.mem_singleton.1 k ▸ ok
  | online x => rw [online_does]; exact leaves_map (fun _ _ => v) (leaves_any _)
theorem names_one (hG : ∀ i j, G.committee i = G.committee j) : ∀ (A : Prog (Move G) Move.Reply α) (y : GameState G), Fair y →
    (∀ a ∈ heads y.1, a.2.Ok) → NamesCorrupt A y
  | .ret _, _, _, _ => trivial
  | .draw _ k, y, h, v => fun b => names_one hG (k b) y h v
  | .ask x k, y, h, v => ⟨by
      rintro ⟨c, r, p, rfl⟩ a ha hr
      have ok : a.transcript.task.Ok := v _ (List.mem_map_of_mem (List.mem_of_getElem? ha))
      cases ht : a.transcript.task with
      | reshare S key ρ =>
        rw [ht] at ok
        obtain ⟨u, ⟨i, hi⟩, -, ne, -, j, hj⟩ := ok
        exact absurd (((mem_filter.1 hj).2.symm.trans (hG j i)).trans (mem_filter.1 (u hi)).2) ne
      | _ => rw [ht] at hr; exact absurd rfl hr,
    leaves_mono (fun r u => names_one hG (k r.1) r.2 u.1 u.2) (leaves_and (fair_host x y h) (valid_host x y h v))⟩
omit [Bad] in
theorem names_none (C : Finset (Party G)) : ∀ (A : Prog (Move G) Move.Reply α) (y : GameState G),
    A.Calls (fun x => decide (∃ c r p, x = .reply c r p ∧ ∃ i ∉ C, p.named i ≠ none)) 0 → @NamesCorrupt G α (Bad.of C) A y
  | .ret _, _, _ => trivial
  | .draw _ k, y, h => fun b => names_none C (k b) y (h b)
  | .ask x k, y, h => ⟨by
      rintro ⟨c, r, p, rfl⟩ a _ _ i hi
      rw [corrupt_eq] at hi
      by_contra ne
      have := h.1
      beta_reduce at this
      rw [decide_eq_true ⟨c, r, p, rfl, i, hi, ne⟩] at this
      exact absurd this (by decide),
    leaves_mono (fun r _ => names_none C (k r.1) r.2 (by simpa using h.2 r.1)) (leaves_any _)⟩
omit [Bad] in
theorem names_met : NamesMet := fun _ C A => letI := Bad.of C
  ⟨fun h => names_one h A _ fair_init fun _ u => absurd u List.not_mem_nil, names_none C A _⟩
end MoulinHelped.Adaptive.Witness
