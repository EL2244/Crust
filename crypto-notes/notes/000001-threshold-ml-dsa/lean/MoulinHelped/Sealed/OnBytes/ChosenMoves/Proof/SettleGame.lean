import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.Plan
import MoulinHelped.Sealed.OnBytes.Proof.SettleGame
import MoulinHelped.Proof.ByteGa
/-! # The game's steps under a hook for wide integers -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open MoulinHelped.Sealed.OnBytes.Settle (Shows shows_party modeX tabling moved Draws owned rest Exit reply_cases Settled settled)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α β : Type}

theorem down_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Common.via_bind ..
theorem down_map (f : α → β) (p : X α) : (down (f <$> p) : Low G β) = f <$> down p := by
  rw [← bind_pure_comp, down_bind, ← bind_pure_comp]; rfl
abbrev hooksL (w : Low G Vals) : Hooks G (Low G) := ⟨down, fun _ => w, fun _ _ => pure, fun a f x s => down (State.padded a f x s)⟩
abbrev hooksX (w : X Vals) : Hooks G X := ⟨id, fun _ => w, fun _ _ => pure, State.padded⟩
theorem settle_down (w w') (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (hooksL w) c p s = down (State.settle (hooksX w') c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim, down_bind]; exact congrArg _ (funext fun y => ih y.1 y.2)
  | send f k _ => simp only [State.settle]; cases s.runs[c]? <;> rfl
  | _ => rfl
theorem settle_any (w w') (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (hooksX w) c p s = State.settle (hooksX w') c p s := by
  induction p generalizing s with
  | ask x k ih =>
    simp only [State.settle]
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim]; exact congrArg _ (funext fun y => ih y.1 y.2)
  | send f k _ => simp only [State.settle]
  | _ => rfl
theorem enter_low (w : Low G Vals) (e : Entry G) (s : State G) : State.enter (hooksL w) e s =
    (if e.transcript.task matches .keygen _ then w else pure 0) >>= fun v => down (State.enter (hooksX (pure v)) e s) := by
  unfold State.enter
  cases e.transcript.task with
  | keygen => simp only [bind_map_left, if_true]; exact congrArg (w >>= ·) (funext fun v => settle_down _ _ ..)
  | batch => exact settle_down _ _ ..
  | reshare => exact settle_down _ _ ..
theorem enter_real (e : Entry G) (s : State G) : State.enter realHooks e s =
    (if e.transcript.task matches .keygen _ then drawWideMask else pure 0) >>= fun v => State.enter (hooksX (pure v)) e s := by
  unfold State.enter
  cases e.transcript.task with
  | keygen => simp only [bind_map_left, if_true]; exact congrArg (drawWideMask >>= ·) (funext fun v => settle_any _ _ ..)
  | batch => exact settle_any _ _ ..
  | reshare => exact settle_any _ _ ..
theorem fastSettle_down (w) (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G) :
    State.fastSettle (hooksL w) c x p s = down (State.fastSettle realHooks c x p s) := by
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
theorem peek_down (w) (a : OnlineRun G) (s : State G) (y : Vals) (p : PostCommit G Unit) :
    State.peekProbed (hooksL w) a s y p = down (State.peekProbed realHooks a s y p) := by
  induction p with
  | ask z k ih => simp only [State.peekProbed, down_bind]; exact congrArg _ (funext fun y => ih y.1)
  | _ => rfl
theorem online_down (w) (x : OnlineMove G) (s : State G) : State.answerProbed (hooksL w) x s = down (State.answerProbed realHooks x s) := by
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
      exacts [rfl, rfl, settle_down _ _ ..]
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
      all_goals first | rfl | exact settle_down _ _ ..
abbrev modeV (G : Setup) (v : Vals) : Mode G (StateT (State G) X) := modeProbed (hooksX (pure v)) fun _ _ _ => pure 0
/-- A mode over the low oracles whose parts but the table, the dithers and the wide integers are those of the game. -/
structure Like (w : Low G Vals) (μ : Mode G (StateT (State G) (Low G))) : Prop where
  first : ∀ w a κ s, μ.firstCommit w a κ s = pure (0, s)
  enter : μ.enter = State.enter (hooksL w)
/-- The wide integers that a move reads. -/
def wideAt (u : Used G) (o : Context G) : Low G Vals :=
  (o.filter fun o => o.2.2 ∧ (o.1.i, o.1.s, o.2.1) ∉ u).elim (down drawWideMask) fun o => wideOf <$> peek (.wide o.1.i o.1.s o.2.1)
theorem like_fed (late u o) : Like (wideAt u.2 o) (fed (G := G) late u o) := ⟨fun _ _ _ _ => rfl, rfl⟩
/-- The step passes the commit point of a key generation. -/
def Wides (a : PrepRun G) (k : PreCommit G (PrepResult G)) : Prop := k matches .done _ ∧ a.transcript.sid.isSome ∧ a.transcript.task matches .keygen _
theorem after_keygen (d : Transcript G) : (d.afterCommit.task matches .keygen _) = (d.task matches .keygen _) := by
  obtain ⟨t, l⟩ := d
  unfold Transcript.afterCommit
  split_ifs
  · rfl
  rcases t with _ | ⟨S, key, K, _ | n, w, T⟩ | _ <;> rfl
variable {μ : Mode G (StateT (State G) (Low G))} {y : Low G Vals}
def entryOf (w : World G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) : World G × Entry G :=
  let w : World G := if (w.committed.lookup I).isSome then w else { w with committed := w.committed ++ [(I, 0)] }
  let no := (w.committed.map (·.1)).idxOf I; let o := w.own a
  (w, ⟨a.party, a.transcript.afterCommit, no, (w.committed.take no).countP (·.1.1 matches .keygen _), κ.revealed,
    κ.out a.party o + Pi.single .pad (padOver a.party (a.transcript.task.padSet a.party) o.streams .online) + (w.committed.lookup I).getD 0 a.party⟩)
theorem commit_eq {Q : Type} {R : Q → Type} {μ : Mode G (StateT (State G) (Prog Q R))} (h : ∀ w a κ s, μ.firstCommit w a κ s = pure (0, s))
    (w : World G) (a κ s) {I} (e : a.transcript.sid = some I) : (World.commit w μ a κ).run s =
      μ.enter (entryOf w a κ I).2 s >>= fun x => pure ((x.1, (entryOf w a κ I).1), x.2) := by
  simp only [World.commit, e, Option.elim, entryOf]
  split_ifs
  · rfl
  · simp only [StateT.run, bind, StateT.bind, pure, StateT.pure, Functor.map, StateT.map, h]; rfl
theorem settle_low (h : Like y μ) (w : World G) (c a k s) :
    (w.settle μ c a k).run s = (if Wides a k then y else pure 0) >>= fun v => down ((w.settle (modeV G v) c a k).run s) := by
  cases k with
  | done κ =>
    rcases e : a.transcript.sid with _ | I
    · rw [if_neg (by simp [Wides, e])]; simp only [World.settle, World.commit, e]; rfl
    simp only [World.settle]
    rw [commit_eq h.first _ _ _ _ (by exact e), h.enter, enter_low, LawfulMonad.bind_assoc]
    refine congrArg₂ _ (if_congr ?_ rfl rfl) (funext fun v => ?_)
    · show (a.transcript.afterCommit.task matches .keygen _) = true ↔ _
      rw [after_keygen]; simp [Wides, e]
    · rw [commit_eq (fun _ _ _ _ => rfl) _ _ _ _ (by exact e), down_bind]; rfl
  | _ => rw [if_neg fun u => by cases u.1]; rfl
theorem settle_real (w : World G) (c a k s) :
    (w.settle (modeX G) c a k).run s = (if Wides a k then drawWideMask else pure 0) >>= fun v => (w.settle (modeV G v) c a k).run s := by
  cases k with
  | done κ =>
    rcases e : a.transcript.sid with _ | I
    · rw [if_neg (by simp [Wides, e])]; simp only [World.settle, World.commit, e]; rfl
    simp only [World.settle]
    rw [commit_eq (fun _ _ _ _ => rfl) _ _ _ _ (by exact e)]
    refine (congrArg (· >>= _) (enter_real ..)).trans ?_
    rw [LawfulMonad.bind_assoc]
    refine congrArg₂ _ (if_congr ?_ rfl rfl) (funext fun v => ?_)
    · show (a.transcript.afterCommit.task matches .keygen _) = true ↔ _
      rw [after_keygen]; simp [Wides, e]
    · rw [commit_eq (fun _ _ _ _ => rfl) _ _ _ _ (by exact e)]; rfl
  | _ => rw [if_neg fun u => by cases u.1]; rfl
theorem enter_seeds (v) (e : Entry G) (s : State G) : OnBytes.Settle.Ends (fun r => ∀ b, r.1 = .sent b → ∀ c, b.seeds c = none) (State.enter (hooksX (pure v)) e s) := by
  have go (c f k s) (h : ∀ o c, (f.body o).seeds c = none) : OnBytes.Settle.Ends (fun r => ∀ b, r.1 = .sent b → ∀ c, b.seeds c = none)
      (State.settle (G := G) (hooksX (pure v)) c (.send f k) s) := by
    simp only [State.settle]
    cases s.runs[c]? with
    | none => exact nofun
    | some a => exact fun b e c => by cases e; exact h ..
  unfold State.enter
  cases e.transcript.task <;> exact go _ _ _ _ fun _ _ => rfl
theorem settledV (v) (w : World G) (c a k s) : OnBytes.Settle.Ends (fun r => Settled w c a k r.1.1 r.1.2) ((w.settle (modeV G v) c a k).run s) := by
  cases k with
  | send f κ => exact ⟨rfl, _, rfl, rfl, rfl, rfl, .inr ⟨f, κ, _, rfl, rfl, nofun, rfl, rfl⟩⟩
  | done κ =>
    simp only [World.settle, World.commit]
    cases a.transcript.sid with
    | none => exact ⟨rfl, _, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, nofun⟩⟩
    | some I =>
      simp only [Option.elim]
      split_ifs <;> exact (enter_seeds v _ s).bind fun x h => ⟨rfl, _, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, h⟩⟩
  | _ => exact ⟨rfl, _, rfl, rfl, rfl, rfl, .inl ⟨rfl, rfl, nofun⟩⟩
theorem wide_law : (unif (Fin 4 → Stream)).map wideOf = (each 1301 fun _ => Moulin.Sampler.wide (13, 0)).map fun v k => ((nth v k : ℤ) : Twin) := by
  rw [← Byte.wide_law]
  refine congrArg (PMF.map · _) (funext fun s => funext fun k => ?_)
  simp only [wideOf, MoulinHelped.wideOf, nth]
  split_ifs <;> simp
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Settle
