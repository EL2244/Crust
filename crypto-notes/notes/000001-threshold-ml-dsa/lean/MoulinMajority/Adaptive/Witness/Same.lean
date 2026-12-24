import MoulinMajority.Adaptive.Witness.Spec
import Moulin.Proof.Signer.Whole.Base
/-! # Plain moves are those of the static game -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinMajority.Correct (Tables)
variable {G : Setup} {α β γ : Type}

/-- The mode of the game. -/
abbrev real [Bad] : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
/-- A path of the static game at the table g. -/
inductive Still [Bad] (g : Tables) : GameState G → List (Move G) → GameState G → Prop
  | nil (y : GameState G) : Still g y [] y
  | cons (x : Move G) (y : GameState G) (r : x.Reply) (y' : GameState G) (xs : List (Move G)) (y'' : GameState G) :
      (r, y') ∈ (fixed g (host real x y)).support → Still g y' xs y'' → Still g y (x :: xs) y''
theorem Path.append {g : Tables} {z z' z'' : Stand G} {xs ys} (h : Path g z xs z') (h' : Path g z' ys z'') : Path g z (xs ++ ys) z'' := by
  induction h with
  | nil => exact h'
  | cons x z r y xs _ hx _ ih => exact .cons x z r y _ _ hx (ih h')
theorem corrupt_eq (C : Finset (Party G)) : @Setup.corrupt (Bad.of C) G = C := by
  ext j; simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => Fin.ext e ▸ hi, fun h => ⟨j, h, rfl⟩⟩
/-- The state with another count of attempts. -/
def spent (n : ℕ) (s : State G) : State G := { s with attemptsSpent := n }
/-- The steps neither read nor write the count of attempts. -/
def Blind (p : State G → X (β × State G)) : Prop := ∀ n s, p (spent n s) = (fun r => (r.1, spent n r.2)) <$> p s
theorem Blind.pure (a : β) : Blind (pure a : StateT (State G) X β) := fun _ _ => rfl
theorem Blind.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} (hp : Blind p) (hf : ∀ b, Blind (f b)) : Blind (p >>= f) := fun n s => by
  show (p (spent n s) >>= fun r => f r.1 r.2) = _ <$> (p s >>= fun r => f r.1 r.2)
  rw [hp, _root_.map_bind, bind_map_left]; exact bind_congr fun r => hf _ _ _
theorem Blind.map {p : StateT (State G) X β} (f : β → γ) (hp : Blind p) : Blind (f <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem blind_serve (a : OnlineRun G) (x : Ask) : Blind fun s => State.serve s a x := fun n s => by
  cases x <;> simp only [State.serve, Functor.map_map, map_pure] <;> rfl
theorem blind_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : Blind (State.settle realHooks c p) := fun n s => by
  induction p generalizing s with
  | done b => rfl
  | fail => rfl
  | send f k ih =>
    simp only [State.settle, show (spent n s).runs = s.runs from rfl]
    cases s.runs[c]? <;> rfl
  | ask x k ih =>
    simp only [State.settle, show (spent n s).runs = s.runs from rfl]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.elim, realHooks, id]
      rw [show (spent n s).serve a x = _ from blind_serve a x n s, _root_.map_bind, bind_map_left]
      exact bind_congr fun r => ih _ _
section
variable [Bad]
theorem blind_enter (e : Entry G) : Blind (State.enter realHooks e) := fun n s => by
  simp only [State.enter]
  split <;> rw [_root_.map_bind] <;> exact bind_congr fun r => blind_settle _ _ n { s with runs := s.runs ++ [_] }
theorem blind_next (c r p) : Blind (State.answer (G := G) realHooks (.next c r p)) := fun n s => by
  simp only [State.answer, show (spent n s).runs = s.runs from rfl, show (spent n s).tags = s.tags from rfl]
  split
  · split
    · rename_i y _
      cases y with
      | inl y => rfl
      | inr y => exact blind_settle _ _ n { s with runs := _ }
    · rfl
  · rfl
theorem blind_commit (w : World G) (a κ) : Blind (World.commit w real a κ) := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact .pure _
  | some I =>
    simp only [Option.elim]
    split
    · exact .bind (.pure _) fun w => .map _ (blind_enter _)
    · exact .bind (.map _ fun _ _ => rfl) fun w => .map _ (blind_enter _)
theorem blind_pre (w : World G) (c a) (p : PreCommit G (PrepResult G)) : Blind (World.settle w real c a p) := by
  cases p with
  | send s k => exact .pure _
  | done κ => exact blind_commit _ _ _
  | fail => exact .pure _
  | ask x k => exact x.elim
theorem blind_table (w : World G) : Blind ((real (G := G)).table w) := fun _ _ => by simp only [mode, Functor.map_map]
theorem blind_dither (w : World G) (a) : Blind ((real (G := G)).dither w a) := fun _ _ => by simp only [mode, Functor.map_map]
theorem blind_takes (t : Task G) (j) : Blind ((real (G := G)).takes t j) := fun _ _ => rfl
theorem blind_reply (w : World G) (c r p) : Blind (answer Task.plan real (.reply c r p) w) := by
  simp only [answer]
  repeat' split
  all_goals first | exact .pure _ | skip
  all_goals repeat' first | exact .pure _ | exact blind_pre _ _ _ _ | exact blind_dither _ _ | exact .map _ (blind_table _) | refine .bind ?_ fun _ => ?_
/-- The attempts that the openings l count. -/
def counted (l : List (Party G × Task G × ℕ)) : ℕ := ((l.filter fun y => y.2.1.IsLeader y.1).map (·.2.2)).sum
theorem sign_open (c ts msg) (s : State G) (n : ℕ)
    (h : ∀ a ∈ s.runs[c]?, n + (if a.transcript.task.IsLeader a.party then ts.length else 0) ≤ G.maxAttempts) :
    State.answer realHooks (.sign c ts msg) (spent n s) = (fun r => (r.1.1, spent (n + counted r.1.2) r.2)) <$> State.open realHooks c ts msg s := by
  simp only [State.answer, State.open, show (spent n s).runs = s.runs from rfl, show (spent n s).attemptsSpent = n from rfl]
  cases ha : s.runs[c]? with
  | none => rfl
  | some a =>
    dsimp only
    rcases hr : a.result with _ | _ | pool
    · rfl
    · rfl
    · dsimp only
      by_cases u : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ ∀ τ ∈ ts, pool.image τ ≠ none
      · rw [if_pos u, if_pos ⟨u.1, u.2.1, u.2.2, h a ha⟩, Functor.map_map]
        refine (blind_settle _ _ _ { s with runs := _ }).trans (map_congr fun r => ?_)
        by_cases l : a.transcript.task.IsLeader a.party <;> simp [counted, l]
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.1, v.2.2.1⟩]; rfl
omit [Bad] in
theorem names_plain (z : Stand G) (c r p) (h : @Plain G (Bad.of z.fallen) (static z) (.reply c r p)) : z.names c p = p := by
  unfold Stand.names
  split
  · rename_i e
    obtain ⟨a, ha, hr⟩ := e
    have : (fun i => if i ∈ z.fallen then p.named i else none) = p.named := funext fun i => by
      split
      · rfl
      · rename_i hi; exact (h a ha hr i (by rw [corrupt_eq]; exact hi)).symm
    rw [this]
  · rfl
omit [Bad] in
theorem same_move : SameMove := by
  intro G z x h
  let _ := Bad.of z.fallen
  have run {β} {p : StateT (World G) (StateT (State G) X) β} (hp : Blind (p z.w)) :
      (fun r => (r.1, static r.2)) <$> ((fun r : β × GameState G => (r.1, { z with w := r.2.1, s := r.2.2 })) <$>
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (p z.w).run z.s)) = (fun r => (r.1.1, r.1.2, r.2)) <$> (p z.w).run (static z).2 := by
    rw [show (p z.w).run (static z).2 = _ from hp _ z.s]
    simp only [Functor.map_map]; rfl
  cases x with
  | look => rfl
  | abort c => exact run (p := answer Task.plan real (.abort c)) (by simp only [answer]; split <;> exact .pure _)
  | reply c r p =>
    simp only [Stand.answer, Stand.move]
    rw [names_plain z c r p h]
    exact run (p := answer Task.plan real (.reply c r p)) (blind_reply _ _ _ _)
  | start j t =>
    have e : answer Task.plan real (.start j t) z.w = begin real j t z.w := by
      simp only [answer, begin]
      refine bind_congr fun b => if_congr ⟨fun u => ⟨u.1, u.2.1, u.2.2.1, u.2.2.2.1⟩, fun u => ⟨u.1, u.2.1, u.2.2.1, u.2.2.2, h⟩⟩ rfl rfl
    have b : Blind (begin real j t z.w) := by
      simp only [begin]
      refine .bind (blind_takes _ _) fun b => ?_
      split
      · exact blind_pre _ _ _ _
      · exact .pure _
    simp only [Stand.answer, Stand.move, host]
    rw [show (static z).1 = z.w from rfl, e, show (begin real j t z.w).run (static z).2 = _ from b _ z.s]
    simp only [Functor.map_map]; rfl
  | online x =>
    cases x with
    | ora o => exact run (p := answer Task.plan real (.online (.ora o))) (.map _ fun _ _ => by simp only [mode, State.answer, Functor.map_map])
    | look => rfl
    | next c r p => exact run (p := answer Task.plan real (.online (.next c r p))) (.map _ (blind_next _ _ _))
    | sign c ts msg =>
      have e := sign_open c ts msg z.s _ h
      show _ = _ <$> ((fun r : Response G × State G => ((r.1, z.w), r.2)) <$> State.answer realHooks (.sign c ts msg) (static z).2)
      rw [show State.answer realHooks (.sign c ts msg) (static z).2 = _ from e]
      simp only [Stand.answer, Stand.move, Functor.map_map]
      refine map_congr fun r => ?_
      simp only [static, spent, List.filter_append, List.map_append, List.sum_append]
      rfl
omit [Bad] in
theorem leaves_bind {P : β → Prop} {Q : γ → Prop} {f : β → X γ} (h : ∀ b, P b → Leaves Q (f b)) : ∀ {p : X β}, Leaves P p → Leaves Q (p >>= f)
  | .ret a, l => h a l
  | .draw _ _, l => fun b => leaves_bind h (l b)
  | .ask _ _, l => fun b => leaves_bind h (l b)
omit [Bad] in
theorem leaves_map {P : β → Prop} {Q : γ → Prop} {f : β → γ} (h : ∀ b, P b → Q (f b)) {p : X β} (l : Leaves P p) : Leaves Q (f <$> p) :=
  leaves_bind (f := fun b => pure (f b)) h l
omit [Bad] in
theorem leaves_any : ∀ p : X β, Leaves (fun _ => True) p
  | .ret _ => trivial
  | .draw _ _ => fun _ => leaves_any _
  | .ask _ _ => fun _ => leaves_any _
omit [Bad] in
theorem leaves_fixed {P : β → Prop} (g : Tables) : ∀ {p : X β}, Leaves P p → ∀ b ∈ (fixed g p).support, P b
  | .ret a, l, b, h => by rw [(PMF.mem_support_pure_iff _ _).1 h]; exact l
  | .draw _ _, l, b, h => let ⟨a, _, h⟩ := (PMF.mem_support_bind_iff _ _ _).1 h; leaves_fixed g (l a) b h
  | .ask _ _, l, b, h => leaves_fixed g (l _) b h
/-- Runs after the commit point and stored shares belong to honest parties. -/
def Good (s : State G) : Prop := (∀ a ∈ s.runs, a.party ∉ G.corrupt) ∧ ∀ y ∈ s.stored, y.1 ∉ G.corrupt
def Kept (p : State G → X (β × State G)) (Q : β → Prop) : Prop := ∀ s, Good s → Leaves (fun r => Q r.1 ∧ Good r.2) (p s)
theorem Kept.pure {a : β} {Q : β → Prop} (h : Q a) : Kept (pure a : StateT (State G) X β) Q := fun _ hs => ⟨h, hs⟩
theorem Kept.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {P Q} (hp : Kept p P) (hf : ∀ b, P b → Kept (f b) Q) : Kept (p >>= f) Q :=
  fun s hs => leaves_bind (fun _ h => hf _ h.1 _ h.2) (hp s hs)
theorem Kept.map {p : StateT (State G) X β} {f : β → γ} {P} {Q : γ → Prop} (hp : Kept p P) (h : ∀ b, P b → Q (f b)) : Kept (f <$> p) Q := by
  rw [map_eq_pure_bind]; exact hp.bind fun b u => .pure (h b u)
omit [Bad] in
theorem leaves_mono {P Q : β → Prop} (h : ∀ b, P b → Q b) : ∀ {p : X β}, Leaves P p → Leaves Q p
  | .ret a, l => h a l
  | .draw _ _, l => fun b => leaves_mono h (l b)
  | .ask _ _, l => fun b => leaves_mono h (l b)
theorem Kept.mono {p : State G → X (β × State G)} {P Q : β → Prop} (hp : Kept p P) (h : ∀ b, P b → Q b) : Kept p Q :=
  fun s hs => leaves_mono (fun _ u => ⟨h _ u.1, u.2⟩) (hp s hs)
theorem Good.set {s : State G} (h : Good s) {c} {a : OnlineRun G} (ha : a.party ∉ G.corrupt) : ∀ b ∈ s.runs.set c a, b.party ∉ G.corrupt :=
  fun b hb => (List.mem_or_eq_of_mem_set hb).elim (h.1 b) fun e => e ▸ ha
theorem kept_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : Kept (State.settle realHooks c p) fun _ => True := fun s hs => by
  induction p generalizing s with
  | done b =>
    refine ⟨trivial, fun a ha => ?_, hs.2⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_modify] at hi
    obtain ⟨b, hb, e⟩ := Option.map_eq_some_iff.1 hi
    have := hs.1 b (List.mem_of_getElem? hb)
    split at e <;> exact e ▸ this
  | fail => exact ⟨trivial, hs⟩
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact ⟨trivial, hs⟩
    | some a => exact ⟨trivial, hs.set (by simp only [ha, Option.getD_some]; exact hs.1 a (List.mem_of_getElem? ha)), hs.2⟩
  | ask x k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact ⟨trivial, hs⟩
    | some a =>
      refine leaves_bind (P := fun r : _ × State G => Good r.2) (fun r h => ih _ _ h) ?_
      cases x with
      | store key sh => exact ⟨hs.1, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hs.1 a (List.mem_of_getElem? ha)) (hs.2 y)⟩
      | report key => exact hs
      | _ => simp only [realHooks, id, State.serve]; exact leaves_map (fun _ _ => by exact hs) (leaves_any _)
theorem Good.add {s : State G} (h : Good s) {a : OnlineRun G} (ha : a.party ∉ G.corrupt) : Good { s with runs := s.runs ++ [a] } :=
  ⟨fun b hb => (List.mem_append.1 hb).elim (h.1 b) fun e => List.mem_singleton.1 e ▸ ha, h.2⟩
theorem kept_enter (e : Entry G) (he : e.party ∉ G.corrupt) : Kept (State.enter realHooks e) fun _ => True := fun s hs => by
  simp only [State.enter]
  split <;> exact leaves_bind (fun _ _ => kept_settle _ _ _ (hs.add he)) (leaves_any _)
theorem kept_next (c r p) : Kept (State.answer (G := G) realHooks (.next c r p)) fun _ => True := fun s hs => by
  simp only [State.answer]
  split
  · rename_i a ha
    have k : ∀ b : OnlineRun G, b.party = a.party → Good { s with runs := s.runs.set c b } := fun b e =>
      ⟨hs.set (e ▸ hs.1 a (List.mem_of_getElem? ha)), hs.2⟩
    split
    · rename_i y _
      cases y with
      | inl y => exact ⟨trivial, k _ rfl⟩
      | inr y => exact kept_settle _ _ _ (k _ rfl)
    · exact ⟨trivial, hs⟩
  · exact ⟨trivial, hs⟩
theorem kept_open (c ts msg) (s : State G) (hs : Good s) : Leaves (fun r => Good r.2 ∧ (r.1.2 = [] ∨
    ∃ a ∈ s.runs[c]?, r.1.2 = [(a.party, a.transcript.task, ts.length)])) (State.open realHooks c ts msg s) := by
  simp only [State.open]
  split
  · rename_i a ha
    have h := hs.1 a (List.mem_of_getElem? ha)
    split
    · split
      · exact leaves_map (fun _ u => ⟨u.2, .inr ⟨a, ha, rfl⟩⟩) (kept_settle _ _ _
          (Good.add (s := { s with runs := s.runs.set c _ }) ⟨hs.set (by exact h), hs.2⟩ (by exact h)))
      · exact ⟨hs, .inl rfl⟩
    · exact ⟨hs, .inl rfl⟩
  · exact ⟨hs, .inl rfl⟩
/-- The party and the task of each run before the commit point. -/
def heads (w : World G) : List (Party G × Task G) := w.runs.map fun a => (a.party, a.transcript.task)
theorem kept_commit (w : World G) (a : PrepRun G) (κ) (ha : a.party ∉ G.corrupt) : Kept (World.commit w real a κ) fun r => r.2.runs = w.runs := by
  unfold World.commit
  cases a.transcript.sid with
  | none => exact .pure rfl
  | some I =>
    simp only [Option.elim]
    split
    · exact .bind (P := (·.runs = w.runs)) (.pure rfl) fun w h => .map (kept_enter _ ha) fun _ _ => h
    · exact .bind (P := (·.runs = w.runs)) (.map (P := fun _ => True) (fun _ hs => ⟨trivial, hs⟩) fun _ _ => rfl) fun w h => .map (kept_enter _ ha) fun _ _ => h
theorem kept_pre (w : World G) (c) (a : PrepRun G) (p : PreCommit G (PrepResult G)) (ha : a.party ∉ G.corrupt) :
    Kept (World.settle w real c a p) fun r => heads r.2 = (heads w).set c (a.party, a.transcript.task) := by
  cases p with
  | send s k => exact .pure (List.map_set ..)
  | done κ => exact (kept_commit _ _ _ (by exact ha)).mono fun r h => by rw [heads, h]; exact List.map_set ..
  | fail => exact .pure (List.map_set ..)
  | ask x k => exact x.elim
omit [Bad] in
theorem heads_set {w : World G} {c} {a : PrepRun G} (h : w.runs[c]? = some a) : (heads w).set c (a.party, a.transcript.task) = heads w := by
  obtain ⟨l, e⟩ := List.getElem?_eq_some_iff.1 h
  have : (heads w)[c]'(by simpa [heads] using l) = (a.party, a.transcript.task) := by simp [heads, e]
  rw [← this, List.set_getElem_self]
omit [Bad] in
theorem heads_stop {w : World G} {c} {a : PrepRun G} (h : w.runs[c]? = some a) : heads { w with runs := w.runs.set c { a with wait := none } } = heads w := by
  rw [← heads_set h]; exact List.map_set ..
theorem kept_reply (w : World G) (c r p) (hw : ∀ a ∈ w.runs, a.party ∉ G.corrupt) :
    Kept (answer Task.plan real (.reply c r p) w) fun y => heads y.2 = heads w := by
  simp only [answer]
  split
  · rename_i a ha
    have h := hw a (List.mem_of_getElem? ha)
    have fin (w' : World G) (hw' : w'.runs = w.runs) (b : PrepRun G) (e : b.party = a.party) (e' : b.transcript.task = a.transcript.task) (k) :
        Kept (World.settle w' real c b k) fun y => heads y.2 = heads w :=
      (kept_pre w' c b k (e ▸ h)).mono fun r u => u.trans (by rw [e, e', heads, hw']; exact heads_set ha)
    have tab (w' : World G) : Kept ((real (G := G)).table w') fun _ => True := fun s hs => leaves_map (fun _ _ => ⟨trivial, hs⟩) (leaves_any _)
    have dith (w' : World G) (b) : Kept ((real (G := G)).dither w' b) fun _ => True := fun s hs => leaves_map (fun _ _ => ⟨trivial, hs⟩) (leaves_any _)
    repeat' split
    all_goals first | exact .pure rfl | exact .pure (heads_stop ha) | skip
    all_goals
      refine .bind (P := fun w' : World G => w'.runs = w.runs) (by first | exact .pure rfl | exact .map (tab _) fun _ _ => rfl) fun w' hw' => ?_
      exact .bind (P := fun _ => True) (by first | exact .pure trivial | exact dith _ _) fun _ _ => fin w' hw' _ (by rfl) (by rfl) _
  · exact .pure rfl
theorem kept_begin (w : World G) (j t) : Kept (begin real j t w) fun y => heads y.2 = heads w ∨
    heads y.2 = heads w ++ [(j, t)] ∧ t.Ok ∧ j ∉ G.corrupt := by
  simp only [begin]
  refine .bind (P := fun _ => True) (fun _ hs => ⟨trivial, hs⟩) fun b _ => ?_
  split
  · rename_i h
    have hj := (mem_sdiff.1 h.2.1).2
    refine (kept_pre _ _ _ _ (by exact hj)).mono fun r u => .inr ⟨u.trans ?_, h.1, hj⟩
    simp [heads]
  · exact .pure (.inl rfl)
end
/-- All runs, shares and openings are those of parties that have not fallen, all tasks are valid, and the caps hold. -/
structure Calm (z : Stand G) : Prop where
  prep : ∀ a ∈ z.w.runs, a.party ∉ z.fallen ∧ a.transcript.task.Ok
  online : ∀ a ∈ z.s.runs, a.party ∉ z.fallen
  stored : ∀ y ∈ z.s.stored, y.1 ∉ z.fallen
  capped : z.Capped
theorem calm_start (l : List (Party G)) : Calm ({ Stand.init with falls := l } : Stand G) :=
  ⟨nofun, nofun, nofun, fun _ => Nat.zero_le _, Nat.zero_le _⟩
theorem Calm.good {z : Stand G} (h : Calm z) : @Good G (Bad.of z.fallen) z.s := by
  unfold Good; rw [corrupt_eq]; exact ⟨h.online, h.stored⟩
theorem count_heads [Bad] (w : World G) (t : Task G) : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) =
    (heads w).countP fun y => y.2.IsLeader y.1 ∧ y.2.cap.1 = t.cap.1 := by rw [heads, List.countP_map]; rfl
theorem Calm.next {z : Stand G} (h : Calm z) {w : World G} {s : State G} {o} (hs : @Good G (Bad.of z.fallen) s)
    (hw : heads w = heads z.w ∨ ∃ j t, heads w = heads z.w ++ [(j, t)] ∧ t.Ok ∧ j ∉ z.fallen ∧ @Plain G (Bad.of z.fallen) (static z) (.start j t))
    (ho : @counted G (Bad.of z.fallen) o ≤ G.maxAttempts) : Calm ⟨z.falls, w, s, o⟩ := by
  let _ := Bad.of z.fallen
  have old : ∀ y ∈ heads z.w, y.1 ∉ z.fallen ∧ y.2.Ok := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact h.prep a ha
  unfold Good at hs; rw [corrupt_eq] at hs
  refine ⟨fun a ha => ?_, hs.1, hs.2, fun t' => ?_, ho⟩
  · have m : (a.party, a.transcript.task) ∈ heads w := List.mem_map_of_mem ha
    obtain e | ⟨j, t, e, ok, hj, -⟩ := hw <;> rw [e] at m
    · exact old _ m
    · refine (List.mem_append.1 m).elim (old _) fun u => ?_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 u); exact ⟨hj, ok⟩
  · have c := h.capped.1 t'
    refine (count_heads w t').le.trans ?_
    rw [count_heads] at c
    obtain e | ⟨j, t, e, -, -, hp⟩ := hw <;> rw [e]
    · exact c
    · rw [List.countP_append, List.countP_singleton]
      split
      · rename_i u
        obtain ⟨l, k⟩ := of_decide_eq_true u
        have hp := hp l
        have e2 : t.cap.2 = t'.cap.2 := by cases t <;> cases t' <;> first | rfl | exact absurd k (by simp [Task.cap])
        rw [show (static z).1 = z.w from rfl, count_heads, k, e2] at hp
        exact hp
      · exact c
/-- A plain move keeps the state calm and adds no fall. -/
theorem calm_move (z : Stand G) (x : Move G) (hz : Calm z) (hx : @Plain G (Bad.of z.fallen) (static z) x) :
    Leaves (fun r => Calm r.2 ∧ r.2.falls = z.falls) (z.answer (.move x)) := by
  let _ := Bad.of z.fallen
  have hon : ∀ a ∈ z.w.runs, a.party ∉ G.corrupt := fun a ha => by rw [corrupt_eq]; exact (hz.prep a ha).1
  have run {β} {p : State G → X ((β × World G) × State G)} (hp : Kept p fun y => heads y.2 = heads z.w) :
      Leaves (fun r : β × Stand G => Calm r.2 ∧ r.2.falls = z.falls) ((fun r : β × GameState G => (r.1, { z with w := r.2.1, s := r.2.2 })) <$>
        ((fun r => (r.1.1, r.1.2, r.2)) <$> p z.s)) := by
    rw [Functor.map_map]
    exact leaves_map (fun r u => ⟨hz.next u.2 (.inl u.1) hz.capped.2, rfl⟩) (hp _ hz.good)
  cases x with
  | look => exact ⟨hz, rfl⟩
  | abort c =>
    refine run (p := answer Task.plan real (.abort c) z.w) ?_
    simp only [answer]
    split
    · rename_i a ha; exact .pure (heads_stop ha)
    · exact .pure rfl
  | reply c r p => exact run (p := answer Task.plan real (.reply c r (z.names c p)) z.w) (kept_reply _ _ _ _ hon)
  | start j t =>
    exact leaves_map (fun r u => ⟨hz.next u.2 (u.1.imp id fun v => ⟨j, t, v.1, v.2.1, by rw [← corrupt_eq z.fallen]; exact v.2.2, hx⟩) hz.capped.2, rfl⟩)
      (kept_begin z.w j t _ hz.good)
  | online x =>
    cases x with
    | ora o => exact fun _ => ⟨hz, rfl⟩
    | look => exact ⟨hz, rfl⟩
    | next c r p => exact run (p := answer Task.plan real (.online (.next c r p)) z.w) (.map (kept_next _ _ _) fun _ _ => rfl)
    | sign c ts msg =>
      refine leaves_map (fun r u => ⟨hz.next u.1 (.inl rfl) ?_, rfl⟩) (kept_open c ts msg _ hz.good)
      obtain e | ⟨a, ha, e⟩ := u.2 <;> rw [e]
      · rw [List.append_nil]; exact hz.capped.2
      · have := hx a ha
        by_cases l : a.transcript.task.IsLeader a.party <;> simpa [counted, l, static] using this
/-- A move that is not plain, where no resharing is valid, is refused by a cap. -/
theorem over_cap (hno : ∀ S key ρ, ¬ (Task.reshare S key ρ : Task G).Ok) {z : Stand G} (hz : Calm z) {x : Move G}
    (hx : ¬ @Plain G (Bad.of z.fallen) (static z) x) : ∃ r, @host (Bad.of z.fallen) G _ _ (@real G (Bad.of z.fallen)) x (static z) = pure (r, static z) := by
  let _ := Bad.of z.fallen
  cases x with
  | look => exact absurd trivial hx
  | abort c => exact absurd trivial hx
  | reply c r p =>
    refine absurd (fun a ha hr => ?_) hx
    have ok := (hz.prep a (List.mem_of_getElem? ha)).2
    cases ht : a.transcript.task with
    | reshare S key ρ => exact absurd (ht ▸ ok) (hno S key ρ)
    | _ => rw [ht] at hr; exact absurd rfl hr
  | start j t =>
    refine ⟨.quiet, ?_⟩
    simp only [host, answer]
    exact congrArg (_ <$> StateT.run · _) (if_neg fun u => hx u.2.2.2.2)
  | online x =>
    cases x with
    | ora o => exact absurd trivial hx
    | look => exact absurd trivial hx
    | next c r p => exact absurd trivial hx
    | sign c ts msg =>
      refine ⟨.quiet, ?_⟩
      have e : State.answer realHooks (.sign c ts msg) (static z).2 = pure (.quiet, (static z).2) := by
        simp only [State.answer]
        split
        · rename_i a ha
          split
          · exact if_neg fun u => hx fun b hb => by rw [ha] at hb; cases hb; exact u.2.2.2
          · rfl
        · rfl
      show _ <$> ((fun r : Response G × State G => ((r.1, z.w), r.2)) <$> State.answer realHooks (.sign c ts msg) (static z).2) = _
      rw [e]; rfl
/-- Where no resharing is valid, each static path is a path of the game with falls, less the moves that a cap refuses. -/
theorem path_of_still {g : Tables} (hno : ∀ S key ρ, ¬ (Task.reshare S key ρ : Task G).Ok) {z : Stand G} (hz : Calm z) {xs y}
    (h : @Still G (Bad.of z.fallen) g (static z) xs y) :
    ∃ (ys : List (Move G)) (z' : Stand G), ys.Sublist xs ∧ Path g z (ys.map .move) z' ∧ z'.falls = z.falls ∧ static z' = y ∧ Calm z' := by
  generalize hB : Bad.of z.fallen = B at h
  generalize hy : static z = y₀ at h
  induction h generalizing z with
  | nil => exact ⟨[], z, .slnil, .nil z, rfl, hy, hz⟩
  | cons x y₀ r y' xs y'' hx _ ih =>
    subst hB hy
    by_cases p : @Plain G (Bad.of z.fallen) (static z) x
    · rw [← same_move G z x p, Up.fixed_map] at hx
      obtain ⟨⟨r', z₁⟩, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
      obtain ⟨c, f⟩ := leaves_fixed g (calm_move z x hz p) _ m
      obtain ⟨ys, z', s, q, f', e', c'⟩ := ih c (by unfold Stand.fallen; rw [f]) (congrArg Prod.snd e)
      exact ⟨x :: ys, z', s.cons₂ x, .cons _ _ r' z₁ _ _ m q, f'.trans f, e', c'⟩
    · obtain ⟨r', e⟩ := over_cap hno hz p
      rw [e] at hx
      obtain ⟨ys, z', s, q⟩ := ih hz rfl (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 hx)).symm
      exact ⟨ys, z', s.cons x, q⟩
end MoulinMajority.Adaptive.Witness
