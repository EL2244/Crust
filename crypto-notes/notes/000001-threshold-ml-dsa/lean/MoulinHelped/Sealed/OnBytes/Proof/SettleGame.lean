import MoulinHelped.Sealed.OnBytes.Proof.Plan
import MoulinHelped.Sealed.Proof.Inner.Fill
/-! # The game's steps, as the step to the game reads them -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

theorem down_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Common.via_bind ..
theorem down_pure (a : α) : (down (pure a) : Low G α) = pure a := rfl
theorem down_map (f : α → β) (p : X α) : (down (f <$> p) : Low G β) = f <$> down p := by
  rw [← bind_pure_comp, down_bind, ← bind_pure_comp]; rfl
theorem settle_down (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (lowHooks G) c p s = down (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim, down_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
  | send f k _ => simp only [State.settle]; cases s.runs[c]? <;> rfl
  | _ => rfl
theorem enter_down (e : Entry G) (s : State G) : State.enter (lowHooks G) e s = down (State.enter realHooks e s) := by
  unfold State.enter
  cases e.transcript.task <;> simp only [down_bind, down_map, settle_down] <;> rfl
theorem fastSettle_down (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    State.fastSettle (lowHooks G) c x p s = down (State.fastSettle realHooks c x p s) := by
  induction p generalizing s with
  | ask z k ih =>
    simp only [State.fastSettle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim, down_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
  | send f k _ =>
    simp only [State.fastSettle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim, down_map]; rfl
  | _ => rfl
theorem peek_down (a : OnlineRun G) (s : State G) (y : Vals) (p : PostCommit G Unit) :
    State.peekProbed (lowHooks G) a s y p = down (State.peekProbed realHooks a s y p) := by
  induction p with
  | ask z k ih => simp only [State.peekProbed, down_bind]; exact congrArg _ (funext fun y => ih y.1)
  | _ => rfl
theorem online_down (x : OnlineMove G) (s : State G) : State.answerProbed (lowHooks G) x s = down (State.answerProbed realHooks x s) := by
  cases x with
  | ora z => rfl
  | look => rfl
  | peek c r =>
    simp only [State.answerProbed]
    rcases s.runs[c]? with _ | a
    · rfl
    rcases s.fast.waits.lookup c with _ | k
    · rfl
    dsimp only; rw [down_map, peek_down]
  | fastNext c r x =>
    simp only [State.answerProbed, State.answer]
    rcases s.runs[c]? with _ | a
    · rfl
    rcases s.fast.waits.lookup c with _ | k
    · rfl
    exact fastSettle_down ..
  | fastSign c ts m x =>
    simp only [State.answerProbed, State.answer]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.result with _ | _ | pool
      · rfl
      · rfl
      dsimp only
      split_ifs
      all_goals first | rfl | exact fastSettle_down ..
  | next c r p =>
    simp only [State.answerProbed, State.answer]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.take s.tags (fun _ => False) r p with _ | y | y
      exacts [rfl, rfl, settle_down ..]
  | sign c ts m =>
    simp only [State.answerProbed, State.answer]
    cases s.runs[c]? with
    | none => rfl
    | some a =>
      dsimp only
      rcases a.result with _ | _ | pool
      · rfl
      · rfl
      dsimp only
      split_ifs
      all_goals first | rfl | exact settle_down ..
abbrev modeX (G : Setup) : Mode G (StateT (State G) X) := modeProbed realHooks fun _ _ _ => pure 0
/-- A mode over the low oracles whose parts but the table and the dithers are those of the game. -/
structure Like (μ : Mode G (StateT (State G) (Low G))) : Prop where
  takes : ∀ t j s, μ.takes t j s = pure ((s.share t j).isSome, s)
  first : ∀ w a κ s, μ.firstCommit w a κ s = pure (0, s)
  enter : μ.enter = State.enter (lowHooks G)
  online : μ.online = State.answerProbed (lowHooks G)
theorem like_fed (late u o) : Like (fed (G := G) late u o) := ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, rfl, rfl⟩
variable {μ : Mode G (StateT (State G) (Low G))}
theorem worldSettle_down (h : Like μ) (w : World G) (c a k s) :
    (w.settle μ c a k).run s = down ((w.settle (modeX G) c a k).run s) := by
  cases k with
  | done κ =>
    simp only [World.settle, World.commit]
    cases a.transcript.sid with
    | none => rfl
    | some I =>
      simp only [Option.elim]
      split_ifs
      · simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Functor.map, StateT.map, h.enter, enter_down]
        exact (down_bind (State.enter realHooks _ s) fun x => pure ((x.1, _), x.2)).symm
      · simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Functor.map, StateT.map, h.enter, h.first, enter_down]
        exact (down_bind (State.enter realHooks _ s) fun x => pure ((x.1, _), x.2)).symm
  | _ => rfl

/-- On each path the result meets Q. -/
def Ends {Z : Type} {W : Z → Type} (Q : α → Prop) : Prog Z W α → Prop
  | .ret a => Q a | .draw _ k => ∀ b, Ends Q (k b) | .ask _ k => ∀ y, Ends Q (k y)
theorem Ends.bind {Z : Type} {W : Z → Type} {P : α → Prop} {Q : β → Prop} {p : Prog Z W α} {f : α → Prog Z W β} (h : Ends P p)
    (h' : ∀ a, P a → Ends Q (f a)) : Ends Q (p >>= f) := by
  induction p with
  | ret a => exact h' a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem Ends.any {Z : Type} {W : Z → Type} (p : Prog Z W α) : Ends (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem Ends.mono {Z : Type} {W : Z → Type} {P Q : α → Prop} {p : Prog Z W α} (h : Ends P p) (u : ∀ a, P a → Q a) : Ends Q p := by
  induction p with
  | ret a => exact u a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem Ends.map {Z : Type} {W : Z → Type} {Q : β → Prop} {p : Prog Z W α} (f : α → β) (h : Ends (fun a => Q (f a)) p) : Ends Q (f <$> p) :=
  h.bind fun _ u => u

/-! ## Seeds in messages -/
/-- Each message shows no dither but the sender's own, and only if it has drawn them. -/
def Shows (t : Task G) (i : Party G) : PreCommit G α → Prop
  | .send s k => (∀ o c d, (s.body o).seeds c = some d → i ∈ t.rounders ∧ t.attempts ≠ 0 ∧ d = o.dither c) ∧ ∀ r l, Shows t i (k r l)
  | .ask x _ => x.elim
  | _ => True
variable {t : Task G} {i : Party G}
theorem Shows.bind {p : PreCommit G α} {f : α → PreCommit G β} (h : Shows t i p) (h' : ∀ a, Shows t i (f a)) : Shows t i (p >>= f) := by
  induction p with
  | done a => exact h' a
  | fail => trivial
  | send s k ih => exact ⟨h.1, fun r l => ih r l (h.2 r l)⟩
  | ask x _ => exact x.elim
theorem shows_exchange {m : Outgoing G (PartyState G)} (h : ∀ o c, (m.body o).seeds c = none) : Shows t i (exchange m : PreCommit G _) :=
  ⟨fun o c d e => (by rw [h] at e; cases e), fun _ _ => trivial⟩
theorem shows_require (p : Prop) : Shows t i (require p : PreCommit G _) := by unfold require; split <;> trivial
theorem shows_fitted (s f l) : Shows t i (fitted s f l : PreCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem shows_listing (s e x) : Shows t i (listing i s e x : PreCommit G _) := (shows_exchange fun _ _ => rfl).bind fun _ => trivial
theorem shows_coin (x) : Shows t i (openCoin t i x) := (shows_listing ..).bind fun _ => (shows_fitted ..).bind fun _ => trivial
theorem audit_seeds (P : Plan) (n : t.attempts ≠ 0) (o r c d) (e : (P.audit t i o r).seeds c = some d) :
    i ∈ t.rounders ∧ t.attempts ≠ 0 ∧ d = o.dither c := by
  simp only [Plan.audit] at e; split_ifs at e with u
  exact ⟨u.1, n, (Option.some.inj e).symm⟩
theorem shows_openings (P : Plan) (p : Program Affine α) : ∀ at' seen n (x : PartyState G → Message G),
    (∀ o c d, (x o).seeds c = some d → i ∈ t.rounders ∧ t.attempts ≠ 0 ∧ d = o.dither c) → Shows t i (P.openings t i p at' seen n x) := by
  induction p with
  | done b => intros; trivial
  | fail => intros; trivial
  | step c k ih => exact fun _ _ _ x h => ⟨h, fun r _ => ih _ _ _ _ _ fun _ _ _ e => by cases e⟩
theorem shows_fold (n R x) : Shows t i (foldRound t i n R x) := (shows_exchange fun _ _ => rfl).bind fun _ => trivial
theorem shows_check (P : Plan) (l n) : Shows t i (P.check t i l n) :=
  (shows_coin _).bind fun _ => (shows_fold ..).bind fun _ => (shows_coin _).bind fun _ =>
    (shows_fold ..).bind fun _ => (shows_coin _).bind fun _ => (shows_require _).bind fun _ =>
    (shows_listing ..).bind fun _ => (shows_fitted ..).bind fun _ => (shows_require _).bind fun _ => (shows_fitted ..).bind fun _ => trivial
theorem shows_packedOpenings (n0 : t.attempts ≠ 0) (r₃) (p : Program Affine α) : ∀ n seen u, Shows t i (Packed.openings t i r₃ p n seen u) := by
  induction p with
  | done b => intros; trivial
  | fail => intros; trivial
  | step c k ih =>
    intro n seen u
    unfold Packed.openings
    by_cases h : n < 11
    · rw [if_pos h]
      refine ⟨fun o c d e => ?_, fun _ _ => ih ..⟩
      by_cases u : n = 4
      · simp only [if_pos u] at e; exact audit_seeds _ n0 _ _ _ _ e
      · simp only [if_neg u] at e; cases e
    · rw [if_neg h]
      refine ⟨fun _ _ _ e => (by cases e), fun _ _ => ?_⟩
      dsimp only; split_ifs <;> trivial
theorem shows_packedFold (n R σ x x' m) : Shows t i (Packed.foldRound t i n R σ x x' m) := (shows_exchange fun _ _ => rfl).bind fun _ => trivial
theorem shows_packedCheck (l l') : Shows t i (Packed.check t i l l') :=
  (shows_listing ..).bind fun _ => (shows_fitted ..).bind fun _ => (shows_require _).bind fun _ =>
    (shows_packedFold ..).bind fun _ => (shows_coin _).bind fun _ =>
    (shows_packedFold ..).bind fun _ => (shows_coin _).bind fun _ => (shows_require _).bind fun _ =>
    (shows_listing ..).bind fun _ => (shows_fitted ..).bind fun _ => (shows_fitted ..).bind fun _ => shows_require _
theorem shows_party (ok : t.Ok) : Shows t i (t.plan.party t i) := by
  refine (shows_exchange fun _ _ => rfl).bind fun _ => ?_
  split_ifs with h h'
  · have n0 : t.attempts ≠ 0 := by
      cases t with
      | batch S key K => have := ok.2.2.2.1; simp only [Task.attempts]; omega
      | _ => exact (h rfl).elim
    exact (shows_exchange fun _ _ => rfl).bind fun _ => (shows_exchange fun _ _ => rfl).bind fun _ => (shows_require _).bind fun _ =>
      (shows_packedOpenings n0 ..).bind fun _ => (shows_packedCheck ..).bind fun _ => (shows_exchange fun _ _ => rfl).bind fun _ =>
      (shows_require _).bind fun _ => trivial
  · refine (shows_exchange fun _ _ => rfl).bind fun _ => (shows_exchange fun _ _ => rfl).bind fun _ => (shows_require _).bind fun _ =>
      (shows_openings _ _ _ _ _ _ fun o c d e => ?_).bind fun _ => (shows_check ..).bind fun _ => (shows_exchange fun _ _ => rfl).bind fun _ => trivial
    by_cases u : t.attempts = 0
    · simp only [if_pos u] at e; cases e
    · simp only [if_neg u] at e; exact audit_seeds _ u _ _ _ _ e
  · exact (shows_exchange fun _ _ => rfl).bind fun _ => (shows_exchange fun _ _ => rfl).bind fun _ => trivial

/-! ## A reply in parts -/
section
variable {m : Type → Type 1} [Monad m]
def tabling (μ : Mode G m) (w : World G) (d : Transcript G) : m (World G) := match d.sid with
  | some I => if (w.tables.lookup I).isSome then pure w else (fun T => { w with tables := (I, T) :: w.tables }) <$> μ.table w
  | none => pure w
def moved (a : PrepRun G) (r : Broadcast G) : PrepRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none }
def Draws (a : PrepRun G) : Prop := a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
def owned (a : PrepRun G) (r : Broadcast G) (p : Private G) (v : ℕ → Pair) : PrepRun G := let t := a.transcript.task
  { moved a r with own := (⟨if a.transcript.past.length = 0 then fun j =>
      if j ∈ G.corrupt ∨ t matches .keygen _ ∨ j ∈ t.receivers ∨ a.party ∈ t.receivers then p.named j else none else a.own.1.named,
    t.receives a.transcript.past.length a.own.1.received p.received, ∅⟩, v) }
def rest (μ : Mode G m) (w : World G) (c : ℕ) (a : PrepRun G) (r : Broadcast G) (p : Private G) (k : PreCommit G (PrepResult G)) :
    m (Response G × World G) := do
  let w ← tabling μ w (moved a r).transcript
  let v ← if Draws a then μ.dither w (moved a r) else pure a.own.2
  w.settle μ c (owned a r p v) k
/-- The run c ends or was over. -/
def Exit (w : World G) (c : ℕ) (y : Response G) (w' : World G) : Prop := (∀ b, y ≠ .sent b) ∧
  (w' = w ∧ (∀ a ∈ w.runs[c]?, a.wait = none ∨ a.log = []) ∨ ∃ a ∈ w.runs[c]?, w' = { w with runs := w.runs.set c { a with wait := none } })
theorem reply_cases (w : World G) (c r p) : (∃ y w', Exit w c y w' ∧ ∀ (m : Type → Type 1) [Monad m] (μ : Mode G m),
      answer Task.plan μ (.reply c r p) w = pure (y, w')) ∨
    ∃ a κ l, w.runs[c]? = some a ∧ a.wait = some κ ∧ (a.transcript.past = [] → ∀ j i, r.nonces j = .inl i → i < w.runs.length) ∧
      ∀ (m : Type → Type 1) [Monad m] (μ : Mode G m), answer Task.plan μ (.reply c r p) w = rest μ w c a r p (κ r l) := by
  rcases ha : w.runs[c]? with _ | a
  · exact .inl ⟨.quiet, w, ⟨nofun, .inl ⟨rfl, by simp [ha]⟩⟩, fun m _ μ => by simp only [answer, ha]⟩
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · refine .inl ⟨.quiet, w, ⟨nofun, .inl ⟨rfl, fun b e => ?_⟩⟩, fun m _ μ => by simp only [answer, ha, hy]⟩
    cases ha.symm.trans e
    rcases hw : a.wait with _ | k
    · exact .inl rfl
    rcases hl : a.log with _ | ⟨x, l⟩
    · exact .inr rfl
    simp [Run.take, hw, hl] at hy
  by_cases u : a.transcript.past.length = 0 ∧ ¬ (r.nonces a.party = .inl c ∧ ∀ j i, r.nonces j = .inl i → i < w.runs.length)
  · exact .inl ⟨.quiet, _, ⟨nofun, .inr ⟨a, ha, rfl⟩⟩, fun m _ μ => by simp only [answer, ha, hy, if_pos u]; rfl⟩
  have tk : ∃ κ s b, a.wait = some κ ∧ a.log.head? = some (s, b) := by
    rcases hw : a.wait with _ | k
    · simp [Run.take, hw] at hy
    rcases hl : a.log.head? with _ | ⟨s, b⟩
    · simp [Run.take, hw, hl] at hy
    exact ⟨k, s, b, rfl, rfl⟩
  obtain ⟨κ, s, b, hw, hl⟩ := tk
  have hy' := hy
  simp only [Run.take, hw, hl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hy'
  rcases y with y | k
  · refine .inl ⟨y, _, ⟨fun b e => ?_, .inr ⟨a, ha, rfl⟩⟩, fun m _ μ => by simp only [answer, ha, hy, if_neg u]; rfl⟩
    subst e
    split_ifs at hy' <;> first | cases hy' | (revert hy'; generalize Finset.min (α := Party G) _ = z; cases z <;> intro e <;> cases e)
  · have : ∃ l, k = κ r l := by
      split_ifs at hy' <;> first | cases hy' | (revert hy'; generalize Finset.min (α := Party G) _ = z; cases z <;> intro e <;> cases e <;> exact ⟨_, rfl⟩)
    obtain ⟨l, rfl⟩ := this
    refine .inr ⟨a, κ, l, rfl, hw, fun e => ?_, fun m _ μ => ?_⟩
    · exact (not_not.1 fun v => u ⟨by rw [e]; rfl, fun x => v x.2⟩ :)
    simp only [answer, ha, hy, if_neg u, rest, tabling, moved]
    by_cases dr : Draws a
    · have dr' := dr; unfold Draws at dr'
      simp only [if_pos dr, if_pos dr']
      rcases Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ with _ | I
      · rfl
      by_cases e : (w.tables.lookup I).isSome
      · simp only [if_pos e]; rfl
      · simp only [if_neg e]; rfl
    · have dr' := dr; unfold Draws at dr'
      simp only [if_neg dr, if_neg dr']
      rcases Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ with _ | I
      · rfl
      by_cases e : (w.tables.lookup I).isSome
      · simp only [if_pos e]; rfl
      · simp only [if_neg e]; rfl
end
/-- What settle leaves: the run c is a with its next wait, and a message is the body of the next step. -/
def Settled (w : World G) (c : ℕ) (a : PrepRun G) (k : PreCommit G (PrepResult G)) (y : Response G) (w' : World G) : Prop :=
  w'.tables = w.tables ∧ ∃ a', w'.runs = w.runs.set c a' ∧ a'.party = a.party ∧ a'.transcript = a.transcript ∧ a'.own = a.own ∧
    (a'.wait = a.wait ∧ a'.log = a.log ∧ (∀ b, y = .sent b → ∀ c, b.seeds c = none) ∨
      ∃ s κ o, k = .send s κ ∧ a'.wait = some κ ∧ a'.log ≠ [] ∧ y = .sent (s.body o) ∧ o.dither = a.own.2)
theorem enter_seeds (e : Entry G) (s : State G) : Ends (fun r => ∀ b, r.1 = .sent b → ∀ c, b.seeds c = none) (State.enter realHooks e s) := by
  have go (c f k s) (h : ∀ o c, (f.body o).seeds c = none) : Ends (fun r => ∀ b, r.1 = .sent b → ∀ c, b.seeds c = none)
      (State.settle (G := G) realHooks c (.send f k) s) := by
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact nofun
    | some a => exact fun b e c => by cases e; exact h ..
  unfold State.enter
  cases e.transcript.task with
  | keygen =>
    dsimp only
    rw [bind_map_left]
    exact (Ends.any _).bind fun x _ => go _ _ _ _ fun _ _ => rfl
  | batch => exact go _ _ _ _ fun _ _ => rfl
  | reshare => exact go _ _ _ _ fun _ _ => rfl
theorem settled (w : World G) (c a k s) : Ends (fun r => Settled w c a k r.1.1 r.1.2) ((w.settle (modeX G) c a k).run s) := by
  cases k with
  | send f κ => exact ⟨rfl, _, rfl, rfl, rfl, rfl, .inr ⟨f, κ, _, rfl, rfl, nofun, rfl, rfl⟩⟩
  | done κ =>
    simp only [World.settle, World.commit]
    cases a.transcript.sid with
    | none => exact ⟨rfl, _, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, nofun⟩⟩
    | some I =>
      simp only [Option.elim]
      split_ifs <;> exact (enter_seeds _ s).bind fun x h => ⟨rfl, _, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, h⟩⟩
  | _ => exact ⟨rfl, _, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, nofun⟩⟩
end MoulinHelped.Sealed.OnBytes.Settle
