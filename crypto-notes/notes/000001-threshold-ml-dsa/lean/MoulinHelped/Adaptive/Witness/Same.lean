import MoulinHelped.Adaptive.Witness.Base
/-! # Plain moves are those of the static game -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Correct (Tables)
variable {G : Setup} {α β γ : Type}

/-- The mode of the game. -/
abbrev real [Bad] : Mode G (StateT (State G) X) := mode realHooks fun _ _ _ => pure 0
/-- A path of the static game at the table g. -/
inductive Still [Bad] (g : Tables) : GameState G → List (Move G) → GameState G → Prop
  | nil (y : GameState G) : Still g y [] y
  | cons (x : Move G) (y : GameState G) (r : x.Reply) (y' : GameState G) (xs : List (Move G)) (y'' : GameState G) :
      (r, y') ∈ (fixed g (host real x y)).support → Still g y' xs y'' → Still g y (x :: xs) y''
/-- The state with another count of attempts and another state of four-round sessions. -/
def dress (n : ℕ × FastState G) (s : State G) : State G := { s with attemptsSpent := n.1, fast := n.2 }
/-- The steps neither read nor write these two fields. -/
def Blind (p : State G → X (β × State G)) : Prop := ∀ n s, p (dress n s) = (fun r => (r.1, dress n r.2)) <$> p s
/-- The state with another count of attempts and other pads. -/
def spent (n : ℕ) (P : List (Transcript G × (Party G → Vals))) (s : State G) : State G := { s with attemptsSpent := n, fast.pads := P }
theorem Blind.self {p : State G → X (β × State G)} (hp : Blind p) (s : State G) : p s = (fun r => (r.1, dress (s.attemptsSpent, s.fast) r.2)) <$> p s := hp (s.attemptsSpent, s.fast) s
theorem Blind.spent {p : State G → X (β × State G)} (hp : Blind p) (n P) (s : State G) : p (spent n P s) = (fun r => (r.1, spent n P r.2)) <$> p s := by
  rw [hp.self s, Functor.map_map]; exact hp (n, { s.fast with pads := P }) s
theorem Blind.fast {p : State G → X (β × State G)} (hp : Blind p) (s : State G) : Leaves (fun r => r.2.fast = s.fast ∧ r.2.attemptsSpent = s.attemptsSpent) (p s) := by
  rw [hp.self s]; exact leaves_map (fun _ _ => ⟨rfl, rfl⟩) (leaves_any _)
/-- What leaves in a round of four. -/
abbrev Pad (G : Setup) := OnlineRun G → Outgoing G OutputShares → Vals → State G → X (Vals × State G)
/-- The hooks of the game with another rule for rounds of four. -/
abbrev withPad (ρ : Pad G) : Hooks G X := ⟨id, fun _ => drawWideMask, fun _ _ => pure, ρ⟩
theorem Blind.pure (a : β) : Blind (pure a : StateT (State G) X β) := fun _ _ => rfl
theorem Blind.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} (hp : Blind p) (hf : ∀ b, Blind (f b)) : Blind (p >>= f) := fun n s => by
  show (p (dress n s) >>= fun r => f r.1 r.2) = _ <$> (p s >>= fun r => f r.1 r.2)
  rw [hp, _root_.map_bind, bind_map_left]; exact bind_congr fun r => hf _ _ _
theorem Blind.map {p : StateT (State G) X β} (f : β → γ) (hp : Blind p) : Blind (f <$> p) := by
  rw [map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem blind_serve (a : OnlineRun G) (x : Ask) : Blind fun s => State.serve s a x := fun n s => by
  cases x <;> simp only [State.serve, Functor.map_map, map_pure] <;> rfl
section
variable [Bad]
theorem blind_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : Blind (State.settle realHooks c p) := fun n s => by
  induction p generalizing s with
  | done b => rfl
  | fail => rfl
  | send f k ih =>
    simp only [State.settle, show (dress n s).runs = s.runs from rfl]
    cases s.runs[c]? <;> rfl
  | ask x k ih =>
    simp only [State.settle, show (dress n s).runs = s.runs from rfl]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      simp only [Option.elim, realHooks, id]
      rw [show (dress n s).serve a x = _ from blind_serve a x n s, _root_.map_bind, bind_map_left]
      exact bind_congr fun r => ih _ _
theorem settle_pad (ρ : Pad G) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : State.settle (withPad ρ) c p = State.settle realHooks c p := by
  funext s
  induction p generalizing s with
  | done b => rfl
  | fail => rfl
  | send f k ih => rfl
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a => exact bind_congr fun r => ih _ _
/-- The mode around another rule for rounds of four. -/
abbrev around (ρ : Pad G) : Mode G (StateT (State G) X) := mode (withPad ρ) fun _ _ _ => pure 0
/-- The mode of the game with early pads. -/
abbrev early : Mode G (StateT (State G) X) := mode earlyHooks fun _ _ _ => pure 0
theorem around_eq (ρ : Pad G) : around ρ = { real with online := State.answer (withPad ρ) } := by
  have : State.enter (withPad ρ) = State.enter (G := G) realHooks := by funext e s; simp only [State.enter, settle_pad]; rfl
  simp only [mode, this]; rfl
omit [Bad] in
/-- The move is no step of a four-round session. -/
def Six : Move G → Prop | .online (.fastSign ..) | .online (.fastNext ..) => False | _ => True
theorem peek_pad (ρ : Pad G) (a : OnlineRun G) (s s' : State G) (p : PostCommit G Unit) : State.peek (withPad ρ) a s p = State.peek realHooks a s' p := by
  induction p with
  | ask x k ih =>
    simp only [State.peek, realHooks, id]
    cases x <;> simp only [State.serve, bind_map_left, pure_bind] <;> first | exact ih _ | exact bind_congr fun r => ih _
  | _ => rfl
theorem online_with (η : Hooks G X) (x : OnlineMove G) (y : GameState G) :
    host (mode η fun _ _ _ => pure 0) (.online x) y = (fun r => (r.1, y.1, r.2)) <$> State.answer η x y.2 := by
  show _ <$> ((fun r : _ × State G => ((r.1, y.1), r.2)) <$> State.answer η x y.2) = _
  rw [Functor.map_map]
theorem host_six (ρ : Pad G) {x : Move G} (h : Six x) (y : GameState G) : host (around ρ) x y = host real x y := by
  rw [around_eq]
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _)
  any_goals first | exact h.elim | rfl
  all_goals
    rw [online_with realHooks]
    refine (online_with (withPad ρ) _ _).trans ?_
    simp only [State.answer, settle_pad, peek_pad ρ _ y.2 y.2]
theorem blind_enter (e : Entry G) : Blind (State.enter realHooks e) := fun n s => by
  simp only [State.enter]
  split <;> rw [_root_.map_bind] <;> exact bind_congr fun r => blind_settle _ _ n { s with runs := s.runs ++ [_] }
theorem blind_next (c r p) : Blind (State.answer (G := G) realHooks (.next c r p)) := fun n s => by
  simp only [State.answer, show (dress n s).runs = s.runs from rfl, show (dress n s).tags = s.tags from rfl]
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
def counted (l : List (Party G × Task G × ℕ)) : ℕ := ((l.filter fun y => y.2.1.IsSpender y.1).map (·.2.2)).sum
theorem sign_open (c ts msg) (s : State G) (n : ℕ) (P)
    (h : ∀ a ∈ s.runs[c]?, n + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts) :
    State.answer realHooks (.sign c ts msg) (spent n P s) = (fun r => (r.1.1, spent (n + counted r.1.2) P r.2)) <$> State.open realHooks c ts msg s := by
  simp only [State.answer, State.open, show (spent n P s).runs = s.runs from rfl, show (spent n P s).attemptsSpent = n from rfl]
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
        refine ((blind_settle _ _).spent _ P { s with runs := _ }).trans (map_congr fun r => ?_)
        by_cases l : a.transcript.task.IsSpender a.party <;> simp [counted, l]
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.1, v.2.2.1⟩]; rfl
/-- The pads among honest signers from the streams l. -/
def padsOf (l : List (Transcript G × Table G)) : List (Transcript G × (Party G → Vals)) := l.map fun y => (y.1, padAmong y.2 (y.1.task.signers \ G.corrupt))
theorem lookup_pads (d : Transcript G) : ∀ l : List (Transcript G × Table G), (padsOf l).lookup d = (l.lookup d).map (padAmong · (d.task.signers \ G.corrupt))
  | [] => rfl
  | (e, π) :: l => by
    by_cases h : d = e
    · subst h; simp [padsOf]
    · simpa only [padsOf, List.map_cons, List.lookup_cons, beq_false_of_ne h] using lookup_pads d l
/-- The rule for rounds of four in the game with falls. -/
abbrev rounds : Rounds G X := ⟨fun _ => sample (unif _), fun π a f x s => pure (s.roundOn π a f x)⟩
theorem three_early (c x n) (p : PostCommit G Unit) (s : State G) (l) : State.fastSettle earlyHooks c x p (spent n (padsOf l) s) =
    (fun r => (r.1.1, spent n (padsOf r.2) r.1.2)) <$> State.fastSettle (rounds.hooks realHooks) c x p s l := by
  induction p generalizing s with
  | done b => rfl
  | fail => rfl
  | ask y k ih =>
    simp only [State.fastSettle, show (spent n (padsOf l) s).runs = s.runs from rfl]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      show (State.serve (spent n (padsOf l) s) a y >>= _) = _ <$> (((·, l) <$> State.serve s a y) >>= _)
      rw [(blind_serve a y).spent, _root_.map_bind, bind_map_left, bind_map_left]
      exact bind_congr fun r => ih _ _
  | send f k ih =>
    simp only [State.fastSettle, show (spent n (padsOf l) s).runs = s.runs from rfl]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      show _ <$> (Option.elim ((padsOf l).lookup a.transcript) _ _ >>= _) = _ <$> ((Option.elim (l.lookup a.transcript) _ _ >>= _) >>= _)
      rw [lookup_pads]
      cases l.lookup a.transcript with
      | none =>
        simp only [Option.map_none, Option.elim_none, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc]
        refine bind_congr fun π => ?_
        show _ <$> pure (if f.holds (s.last a) then _ else _) = _
        split_ifs <;> simp only [map_pure, pure_bind, padsOf, List.map_append] <;> rfl
      | some π =>
        simp only [Option.map_some, Option.elim_some, pure_bind]
        show _ <$> pure (if f.holds (s.last a) then _ else _) = _
        split_ifs <;> rfl
theorem three_open (c ts msg x) (s : State G) (n : ℕ) (l)
    (h : ∀ a ∈ s.runs[c]?, n + (if a.transcript.task.IsSpender a.party then ts.length else 0) ≤ G.maxAttempts) :
    State.answer earlyHooks (.fastSign c ts msg x) (spent n (padsOf l) s) =
      (fun r => (r.1.1.1, spent (n + counted r.1.1.2) (padsOf r.2) r.1.2)) <$> State.openFour (rounds.hooks realHooks) c ts msg x s l := by
  simp only [State.answer, State.openFour, show (spent n (padsOf l) s).runs = s.runs from rfl, show (spent n (padsOf l) s).attemptsSpent = n from rfl]
  cases ha : s.runs[c]? with
  | none => rfl
  | some a =>
    dsimp only
    rcases hr : a.result with _ | _ | pool
    · rfl
    · rfl
    · dsimp only
      by_cases u : ts ≠ [] ∧ ts.Pairwise (· < ·) ∧ (∀ τ ∈ ts, pool.image τ ≠ none) ∧ a.party ∈ a.transcript.task.signers
      · rw [if_pos u, if_pos ⟨u.1, u.2.1, u.2.2.1, h a ha, u.2.2.2⟩]
        refine (three_early _ _ _ _ { s with runs := _ } l).trans ?_
        show _ = _ <$> (State.fastSettle (rounds.hooks realHooks) _ _ _ _ l >>= _)
        rw [_root_.map_bind, map_eq_pure_bind]
        refine bind_congr fun r => ?_
        by_cases l : a.transcript.task.IsSpender a.party <;> simp [counted, l]
      · rw [if_neg u, if_neg fun v => u ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.2⟩]; rfl
theorem three_reply (c r x) (s : State G) (n : ℕ) (l) : State.answer earlyHooks (.fastNext c r x) (spent n (padsOf l) s) =
    (fun r => (r.1.1, spent n (padsOf r.2) r.1.2)) <$> State.answer (rounds.hooks realHooks) (.fastNext c r x) s l := by
  simp only [State.answer, show (spent n (padsOf l) s).runs = s.runs from rfl, show (spent n (padsOf l) s).fast.waits = s.fast.waits from rfl]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c
  iterate 3 rfl
  exact three_early _ _ _ _ { s with runs := _, fast.waits := _ } l
theorem peek_does (c r) (s : State G) : State.answer realHooks (.peek c r) s =
    (·, s) <$> (match s.runs[c]?, s.fast.waits.lookup c with | some a, some k => State.peek realHooks a GameState.init.2 (k r 0) | _, _ => pure .other) := by
  simp only [State.answer]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c
  iterate 3 rfl
  exact congrArg ((·, s) <$> ·) (peek_pad State.padded _ s _ _)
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
theorem same_six (z : Stand G) (x : Move G) (h : @Plain G (Bad.of z.fallen) (static z) x) (six : Six x) : letI := Bad.of z.fallen
    (fun r => (r.1, static r.2)) <$> z.answer (.move x) = host real x (static z) := by
  let _ := Bad.of z.fallen
  have run {β} {p : StateT (World G) (StateT (State G) X) β} (hp : Blind (p z.w)) :
      (fun r => (r.1, static r.2)) <$> ((fun r : β × GameState G => (r.1, { z with w := r.2.1, s := r.2.2 })) <$>
        ((fun r => (r.1.1, r.1.2, r.2)) <$> (p z.w).run z.s)) = (fun r => (r.1.1, r.1.2, r.2)) <$> (p z.w).run (static z).2 := by
    rw [show (p z.w).run (static z).2 = _ from hp.spent _ _ z.s]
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
    rw [show (static z).1 = z.w from rfl, e, show (begin real j t z.w).run (static z).2 = _ from b.spent _ _ z.s]
    simp only [Functor.map_map]; rfl
  | online x =>
    cases x with
    | ora o => exact run (p := answer Task.plan real (.online (.ora o))) (.map _ fun _ _ => by simp only [mode, State.answer, Functor.map_map])
    | look => rfl
    | next c r p => exact run (p := answer Task.plan real (.online (.next c r p))) (.map _ (blind_next _ _ _))
    | sign c ts msg =>
      have e := sign_open c ts msg z.s _ (padsOf z.links) h
      show _ = _ <$> ((fun r : Response G × State G => ((r.1, z.w), r.2)) <$> State.answer realHooks (.sign c ts msg) (static z).2)
      rw [show State.answer realHooks (.sign c ts msg) (static z).2 = _ from e]
      simp only [Stand.answer, Stand.move, Functor.map_map]
      refine map_congr fun r => ?_
      simp only [static, spent, List.filter_append, List.map_append, List.sum_append]
      rfl
    | fastSign => exact six.elim
    | fastNext => exact six.elim
    | peek c r =>
      simp only [Stand.answer, Stand.move, online_with, peek_does, Functor.map_map]
      rfl
omit [Bad] in
theorem same_move : SameMove := by
  intro G z x h
  let _ := Bad.of z.fallen
  by_cases six : Six x
  · exact (same_six z x h six).trans (host_six _ six _).symm
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ | _)
  all_goals first | exact (six trivial).elim | skip
  · rw [online_with, show State.answer earlyHooks _ (static z).2 = _ from three_open c ts msg x z.s _ z.links h]
    simp only [Stand.answer, Stand.move, Functor.map_map]
    refine map_congr fun r => ?_
    simp only [static, spent, List.filter_append, List.map_append, List.sum_append]
    rfl
  · rw [online_with, show State.answer earlyHooks _ (static z).2 = _ from three_reply c r x z.s _ z.links]
    simp only [Stand.answer, Stand.move, Functor.map_map]
    rfl
/-- Runs after the commit point and stored shares belong to honest parties. -/
def Good (s : State G) : Prop := (∀ a ∈ s.runs, a.party ∉ G.corrupt) ∧ ∀ y ∈ s.stored, y.1 ∉ G.corrupt
def Kept (p : State G → X (β × State G)) (Q : β → Prop) : Prop := ∀ s, Good s → Leaves (fun r => Q r.1 ∧ Good r.2) (p s)
theorem Kept.pure {a : β} {Q : β → Prop} (h : Q a) : Kept (pure a : StateT (State G) X β) Q := fun _ hs => ⟨h, hs⟩
theorem Kept.bind {p : StateT (State G) X β} {f : β → StateT (State G) X γ} {P Q} (hp : Kept p P) (hf : ∀ b, P b → Kept (f b) Q) : Kept (p >>= f) Q :=
  fun s hs => leaves_bind (fun _ h => hf _ h.1 _ h.2) (hp s hs)
theorem Kept.map {p : StateT (State G) X β} {f : β → γ} {P} {Q : γ → Prop} (hp : Kept p P) (h : ∀ b, P b → Q (f b)) : Kept (f <$> p) Q := by
  rw [map_eq_pure_bind]; exact hp.bind fun b u => .pure (h b u)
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
def tops (s : State G) : List (Party G × Task G) × ℕ := (s.runs.map fun a => (a.party, a.transcript.task), s.attemptsSpent)
omit [Bad] in
theorem tops_set {s : State G} {c} {a b : OnlineRun G} (h : s.runs[c]? = some a) (e : (b.party, b.transcript.task) = (a.party, a.transcript.task)) :
    (s.runs.set c b).map (fun a => (a.party, a.transcript.task)) = (tops s).1 := by
  obtain ⟨l, e'⟩ := List.getElem?_eq_some_iff.1 h
  have : (tops s).1[c]'(by simpa [tops] using l) = (a.party, a.transcript.task) := by simp [tops, e']
  rw [List.map_set, e, ← this]; exact List.set_getElem_self _
/-- The rule for rounds of four keeps runs, shares and the count of attempts. -/
def Mild (ρ : Pad G) : Prop := ∀ a f x s, Leaves (fun r => r.2.runs = s.runs ∧ r.2.stored = s.stored ∧ r.2.attemptsSpent = s.attemptsSpent) (ρ a f x s)
theorem mild_real : Mild (G := G) State.padded := fun a f x s => by
  unfold State.padded
  dsimp only
  split
  · exact leaves_bind (fun _ _ => by exact ⟨rfl, rfl, rfl⟩) (leaves_any _)
  · exact ⟨rfl, rfl, rfl⟩
theorem mild_early : Mild (G := G) earlyHooks.pad := fun a f x s => by
  refine leaves_bind (P := fun r : _ × State G => r.2.runs = s.runs ∧ r.2.stored = s.stored ∧ r.2.attemptsSpent = s.attemptsSpent) (fun r h => ?_) ?_
  · show _ ∧ _
    split <;> exact h
  · cases s.fast.pads.lookup a.transcript
    exacts [leaves_map (fun _ _ => ⟨rfl, rfl, rfl⟩) (leaves_any _), ⟨rfl, rfl, rfl⟩]
theorem three_both {ρ : Pad G} (hρ : Mild ρ) (c x) (p : PostCommit G Unit) (s : State G) :
    Leaves (fun r => tops r.2 = tops s ∧ (Good s → Good r.2)) (State.fastSettle (withPad ρ) c x p s) := by
  induction p generalizing s with
  | done b => exact ⟨rfl, id⟩
  | fail => exact ⟨rfl, id⟩
  | send f k ih =>
    simp only [State.fastSettle]
    cases ha : s.runs[c]? with
    | none => exact ⟨rfl, id⟩
    | some a =>
      refine leaves_map (fun ⟨v, s'⟩ h => ?_) (hρ a f x s)
      obtain ⟨h₁, h₂, h₃⟩ : s'.runs = s.runs ∧ s'.stored = s.stored ∧ s'.attemptsSpent = s.attemptsSpent := h
      exact ⟨Prod.ext (by simp only [tops, h₁]; exact tops_set ha rfl) h₃, fun hs => ⟨by
        simp only [h₁]; exact hs.set (by exact hs.1 a (List.mem_of_getElem? ha)), by simp only [h₂]; exact hs.2⟩⟩
  | ask y k ih =>
    simp only [State.fastSettle]
    cases ha : s.runs[c]? with
    | none => exact ⟨rfl, id⟩
    | some a =>
      refine leaves_bind (P := fun r : _ × State G => tops r.2 = tops s ∧ (Good s → Good r.2))
        (fun r h => leaves_mono (fun _ u => ⟨u.1.trans h.1, fun v => u.2 (h.2 v)⟩) (ih _ _)) ?_
      cases y with
      | store key sh => exact ⟨rfl, fun hs => ⟨hs.1, fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hs.1 a (List.mem_of_getElem? ha)) (hs.2 y)⟩⟩
      | report key => exact ⟨rfl, id⟩
      | _ => simp only [id, State.serve]; exact leaves_map (fun _ _ => by exact ⟨rfl, id⟩) (leaves_any _)
theorem tops_three {ρ : Pad G} (hρ : Mild ρ) (c ts msg x) (s : State G) : Leaves (fun y => (y.2 = s ∨ ∃ a ∈ s.runs[c]?,
    tops y.2 = ((tops s).1 ++ [(a.party, a.transcript.task)], s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) ∧
    y.2.attemptsSpent ≤ G.maxAttempts) ∧ (Good s → Good y.2)) (State.answer (withPad ρ) (.fastSign c ts msg x) s) := by
  simp only [State.answer]
  split
  · rename_i a ha
    split
    · generalize hm : (if a.transcript.task.IsSpender a.party then ts.length else 0) = m
      split
      · rename_i u
        refine leaves_mono (fun _ v => ⟨.inr ⟨a, ha, Eq.trans v.1 (Prod.ext ?_ (by rw [hm]; rfl)), (congrArg Prod.snd v.1).trans_le u.2.2.2.1⟩,
          fun hs => v.2 ?_⟩) (three_both hρ _ _ _ _)
        · exact (List.map_append ..).trans (congrArg (· ++ _) (tops_set ha rfl))
        · have h := hs.1 a (List.mem_of_getElem? ha)
          exact Good.add (s := { s with runs := s.runs.set c _, attemptsSpent := _ }) ⟨hs.set (by exact h), hs.2⟩ (by exact h)
      · exact ⟨.inl rfl, id⟩
    · exact ⟨.inl rfl, id⟩
  · exact ⟨.inl rfl, id⟩
theorem tops_reply {ρ : Pad G} (hρ : Mild ρ) (c r x) (s : State G) :
    Leaves (fun y => tops y.2 = tops s ∧ (Good s → Good y.2)) (State.answer (withPad ρ) (.fastNext c r x) s) := by
  simp only [State.answer]
  cases ha : s.runs[c]? <;> cases s.fast.waits.lookup c
  iterate 3 exact ⟨rfl, id⟩
  exact leaves_mono (fun _ u => ⟨u.1.trans (Prod.ext (tops_set ha rfl) rfl),
    fun hs => u.2 ⟨hs.set (by have := hs.1 _ (List.mem_of_getElem? ha); exact this), hs.2⟩⟩) (three_both hρ _ _ _ _)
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
  opened : ∀ y ∈ z.opened, y.1 ∉ z.fallen
  last : CappedAt z z.fallen
theorem Calm.capped {z : Stand G} (h : Calm z) : z.Capped := capped_iff_at.2 fun _ u => h.last.mono u (fun a m => (h.prep a m).1) h.opened
theorem calm_start (l : List (Party G)) : Calm ({ Stand.init with falls := l } : Stand G) :=
  ⟨nofun, nofun, nofun, nofun, fun _ => Nat.zero_le _, Nat.zero_le _⟩
theorem Calm.good {z : Stand G} (h : Calm z) : @Good G (Bad.of z.fallen) z.s := by
  unfold Good; rw [corrupt_eq]; exact ⟨h.online, h.stored⟩
theorem count_heads [Bad] (w : World G) (t : Task G) : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) =
    (heads w).countP fun y => y.2.IsLeader y.1 ∧ y.2.cap.1 = t.cap.1 := by rw [heads, List.countP_map]; rfl
theorem Calm.next {z : Stand G} (h : Calm z) {w : World G} {s : State G} {o l} (hs : @Good G (Bad.of z.fallen) s)
    (hw : heads w = heads z.w ∨ ∃ j t, heads w = heads z.w ++ [(j, t)] ∧ t.Ok ∧ j ∉ z.fallen ∧ @Plain G (Bad.of z.fallen) (static z) (.start j t))
    (ho : @counted G (Bad.of z.fallen) o ≤ G.maxAttempts) (hp : ∀ y ∈ o, y.1 ∉ z.fallen := by exact Calm.opened ‹_›) : Calm ⟨z.falls, w, s, o, l⟩ := by
  let _ := Bad.of z.fallen
  have old : ∀ y ∈ heads z.w, y.1 ∉ z.fallen ∧ y.2.Ok := fun y hy => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hy; exact h.prep a ha
  unfold Good at hs; rw [corrupt_eq] at hs
  refine ⟨fun a ha => ?_, hs.1, hs.2, hp, fun t' => ?_, ho⟩
  · have m : (a.party, a.transcript.task) ∈ heads w := List.mem_map_of_mem ha
    obtain e | ⟨j, t, e, ok, hj, -⟩ := hw <;> rw [e] at m
    · exact old _ m
    · refine (List.mem_append.1 m).elim (old _) fun u => ?_
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.1 u); exact ⟨hj, ok⟩
  · have c := h.last.1 t'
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
    exact leaves_map (fun r u => ⟨hz.next u.2 (.inl u.1) hz.last.2, rfl⟩) (hp _ hz.good)
  have three {x : Move G} (hx : Plain (static z) x) (e : Leaves (fun r => r.2.falls = z.falls ∧ r.2.w = z.w ∧ ∀ y ∈ r.2.opened, y.1 ∉ z.fallen) (z.answer (.move x)))
      (l : Leaves (fun r => Good r.2.2 ∧ r.2.2.attemptsSpent ≤ G.maxAttempts) (host early x (static z))) :
      Leaves (fun r => Calm r.2 ∧ r.2.falls = z.falls) (z.answer (.move x)) := by
    rw [← same_move G z x hx] at l
    refine leaves_mono (fun ⟨_, _, _, _, _, _⟩ u => ?_) (leaves_and e (leaves_of_map l))
    obtain ⟨⟨rfl, rfl, o⟩, u, v⟩ := u
    exact ⟨hz.next u (.inl rfl) v o, rfl⟩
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
    exact leaves_map (fun r u => ⟨hz.next u.2 (u.1.imp id fun v => ⟨j, t, v.1, v.2.1, by rw [← corrupt_eq z.fallen]; exact v.2.2, hx⟩) hz.last.2, rfl⟩)
      (kept_begin z.w j t _ hz.good)
  | online x =>
    cases x with
    | ora o => exact fun _ => ⟨hz, rfl⟩
    | look => exact ⟨hz, rfl⟩
    | next c r p => exact run (p := answer Task.plan real (.online (.next c r p)) z.w) (.map (kept_next _ _ _) fun _ _ => rfl)
    | sign c ts msg =>
      refine leaves_map (fun r u => ⟨hz.next u.1 (.inl rfl) ?_ ?_, rfl⟩) (kept_open c ts msg _ hz.good)
      all_goals obtain e | ⟨a, ha, e⟩ := u.2 <;> rw [e]
      · rw [List.append_nil]; exact hz.last.2
      · have := hx a ha
        by_cases l : a.transcript.task.IsSpender a.party <;> simpa [counted, l, static] using this
      · rw [List.append_nil]; exact hz.opened
      · exact fun y m => (List.mem_append.1 m).elim (hz.opened y) fun v => List.mem_singleton.1 v ▸ hz.online a (List.mem_of_getElem? ha)
    | fastSign c ts msg x =>
      refine three hx (leaves_map (P := fun r => ∀ y ∈ r.1.1.2, y.1 ∉ z.fallen)
        (fun _ u => ⟨rfl, rfl, fun y m => (List.mem_append.1 m).elim (hz.opened y) (u y)⟩) ?_) ?_
      · simp only [State.openFour]
        cases ha : z.s.runs[c]? with
        | none => exact nofun
        | some a =>
          dsimp only
          rcases a.result with _ | _ | pool
          iterate 2 exact nofun
          dsimp only
          split_ifs
          · exact leaves_bind (fun _ _ y m => List.mem_singleton.1 m ▸ hz.online a (List.mem_of_getElem? ha)) (leaves_any _)
          · exact nofun
      rw [online_with]
      exact leaves_map (fun _ u => ⟨u.2 hz.good, u.1.elim (fun e => e ▸ hz.last.2) fun ⟨_, _, v⟩ => v.2⟩) (tops_three mild_early c ts msg x _)
    | fastNext c r x =>
      refine three hx (leaves_map (fun _ _ => ⟨rfl, rfl, hz.opened⟩) (leaves_any _)) ?_
      rw [online_with]
      exact leaves_map (fun _ u => ⟨u.2 hz.good, (congrArg Prod.snd u.1).trans_le hz.last.2⟩) (tops_reply mild_early c r x _)
    | peek c r =>
      simp only [Stand.answer, Stand.move, online_with, peek_does, Functor.map_map]
      exact leaves_map (fun _ _ => ⟨hz, rfl⟩) (leaves_any _)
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
    | fastNext c r x => exact absurd trivial hx
    | peek c r => exact absurd trivial hx
    | fastSign c ts msg x =>
      refine ⟨.quiet, ?_⟩
      have e : State.answer realHooks (.fastSign c ts msg x) (static z).2 = pure (.quiet, (static z).2) := by
        simp only [State.answer]
        split
        · rename_i a ha
          split
          · exact if_neg fun u => hx fun b hb => by rw [ha] at hb; cases hb; exact u.2.2.2.1
          · rfl
        · rfl
      rw [online_with, e]; rfl
/-- A move that is no step of a four-round session keeps the streams for pads and the state of these sessions. -/
theorem six_side (z : Stand G) {x : Move G} (six : Six x) : Leaves (fun r => r.2.links = z.links ∧ r.2.s.fast = z.s.fast ∧
    ((∀ c ts m, x ≠ .online (.sign c ts m)) → r.2.opened = z.opened)) (z.answer (.move x)) := by
  let _ := Bad.of z.fallen
  have run {β} {p : State G → X ((β × World G) × State G)} (hp : Blind p) {Q : Prop} :
      Leaves (fun r : β × Stand G => r.2.links = z.links ∧ r.2.s.fast = z.s.fast ∧ (Q → r.2.opened = z.opened))
        ((fun r : β × GameState G => (r.1, { z with w := r.2.1, s := r.2.2 })) <$> ((fun r => (r.1.1, r.1.2, r.2)) <$> p z.s)) := by
    rw [Functor.map_map]
    exact leaves_map (fun r u => ⟨rfl, u.1, fun _ => rfl⟩) (hp.fast _)
  cases x with
  | look => exact ⟨rfl, rfl, fun _ => rfl⟩
  | abort c => exact run (p := answer Task.plan real (.abort c) z.w) (by simp only [answer]; split <;> exact .pure _)
  | reply c r p => exact run (p := answer Task.plan real (.reply c r (z.names c p)) z.w) (blind_reply _ _ _ _)
  | start j t =>
    refine leaves_map (fun r u => ⟨rfl, u.1, fun _ => rfl⟩) (Blind.fast (p := begin real j t z.w) ?_ _)
    simp only [begin]
    refine .bind (blind_takes _ _) fun b => ?_
    split
    · exact blind_pre _ _ _ _
    · exact .pure _
  | online x =>
    cases x with
    | ora o => exact fun _ => ⟨rfl, rfl, fun _ => rfl⟩
    | look => exact ⟨rfl, rfl, fun _ => rfl⟩
    | next c r p => exact run (p := answer Task.plan real (.online (.next c r p)) z.w) (.map _ (blind_next _ _ _))
    | sign c ts msg =>
      refine leaves_map (P := fun r => r.2.fast = z.s.fast) (fun r u => ⟨rfl, u, fun v => absurd rfl (v c ts msg)⟩) ?_
      simp only [State.open]
      repeat' split
      all_goals first | exact leaves_map (fun _ u => u.1) ((blind_settle _ _).fast _) | rfl
    | fastSign => exact six.elim
    | fastNext => exact six.elim
    | peek c r =>
      simp only [Stand.answer, Stand.move, online_with, peek_does, Functor.map_map]
      exact leaves_map (fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩) (leaves_any _)
/-- Where no resharing is valid and no four-round session is open or opens, each static path is a path of the game with falls, less the moves that a
cap refuses and the replies that no run waits for. -/
theorem path_of_still {g : Tables} (hno : ∀ S key ρ, ¬ (Task.reshare S key ρ : Task G).Ok) {z : Stand G} (hz : Calm z) (hw : z.s.fast.waits = []) {xs y}
    (hx : ∀ x ∈ xs, ∀ c ts m u, x ≠ .online (.fastSign c ts m u)) (h : @Still G (Bad.of z.fallen) g (static z) xs y) :
    ∃ (ys : List (Move G)) (z' : Stand G), ys.Sublist xs ∧ Path g z (ys.map .move) z' ∧ z'.falls = z.falls ∧ static z' = y ∧ Calm z' ∧
      z'.links = z.links ∧ z'.s.fast = z.s.fast ∧ ((∀ x ∈ xs, ∀ c ts m, x ≠ .online (.sign c ts m)) → z'.opened = z.opened) := by
  generalize hB : Bad.of z.fallen = B at h
  generalize hy : static z = y₀ at h
  induction h generalizing z with
  | nil => exact ⟨[], z, .slnil, .nil z, rfl, hy, hz, rfl, rfl, fun _ => rfl⟩
  | cons x y₀ r y' xs y'' hm _ ih =>
    subst hB hy
    replace ih := fun {z} a b => @ih z a b fun x m => hx x (List.mem_cons_of_mem _ m)
    have skip {r'} (e : @host (Bad.of z.fallen) G _ _ (@real G (Bad.of z.fallen)) x (static z) = pure (r', static z)) :
        ∃ (ys : List (Move G)) (z' : Stand G), ys.Sublist (x :: xs) ∧ Path g z (ys.map .move) z' ∧ z'.falls = z.falls ∧ static z' = y'' ∧ Calm z' ∧
          z'.links = z.links ∧ z'.s.fast = z.s.fast ∧ ((∀ u ∈ x :: xs, ∀ c ts m, u ≠ .online (.sign c ts m)) → z'.opened = z.opened) := by
      rw [e] at hm
      obtain ⟨ys, z', s, a, b, c, d, e, f, o⟩ := ih hz hw rfl (congrArg Prod.snd ((PMF.mem_support_pure_iff _ _).1 hm)).symm
      exact ⟨ys, z', s.cons x, a, b, c, d, e, f, fun u => o fun x m => u x (List.mem_cons_of_mem _ m)⟩
    by_cases six : Six x
    · by_cases p : @Plain G (Bad.of z.fallen) (static z) x
      · rw [← same_six z x p six, Up.fixed_map] at hm
        obtain ⟨⟨r', z₁⟩, m, e⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
        obtain ⟨c, f⟩ := leaves_fixed g (calm_move z x hz p) _ m
        obtain ⟨l₁, l₂, l₃⟩ := leaves_fixed g (six_side z six) _ m
        obtain ⟨ys, z', s, q, f', e', c', k₁, k₂, k₃⟩ := ih c (l₂ ▸ hw) (by unfold Stand.fallen; rw [f]) (congrArg Prod.snd e)
        exact ⟨x :: ys, z', s.cons_cons x, .cons _ _ r' z₁ _ _ m q, f'.trans f, e', c', k₁.trans l₁, k₂.trans l₂,
          fun u => (k₃ fun x m => u x (List.mem_cons_of_mem _ m)).trans (l₃ (u x List.mem_cons_self))⟩
      · exact (over_cap hno hz p).elim fun _ e => skip e
    · rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ | _)
      all_goals first | exact (six trivial).elim | skip
      · exact absurd rfl (hx _ List.mem_cons_self c ts msg x)
      · refine skip (r' := .quiet) ?_
        rw [@online_with G (Bad.of z.fallen)]
        simp only [State.answer, show (static z).2.fast.waits = [] from hw, List.lookup_nil]
        cases (static z).2.runs[c]? <;> rfl
end MoulinHelped.Adaptive.Witness
