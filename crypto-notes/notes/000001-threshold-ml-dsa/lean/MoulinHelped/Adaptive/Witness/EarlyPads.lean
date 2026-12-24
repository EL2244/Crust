import MoulinHelped.Adaptive.Witness.Same
import Common.Hops.Proof.LawPlay
/-! # The time at which pads are drawn does not matter -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β γ : Type}

/-- The pads of honest signers by transcript. -/
abbrev PadList (G : Setup) := List (Transcript G × (Party G → Vals))
/-- The state with the pads P. -/
def repad (P : PadList G) (s : State G) : State G := { s with fast.pads := P }
theorem Blind.repad {p : State G → X (β × State G)} (hp : Blind p) (P) (s : State G) : p (repad P s) = (fun r => (r.1, repad P r.2)) <$> p s := by
  rw [hp.self s, Functor.map_map]; exact hp (s.attemptsSpent, { s.fast with pads := P }) s
/-- Both states, with the pads P. -/
def padded (P : PadList G) (y : GameState G) : GameState G := (y.1, repad P y.2)
/-- A reply with both states, with the pads P. -/
def put (P : PadList G) (r : β × GameState G) : β × GameState G := (r.1, padded P r.2)
/-- A step of a round: its transcript, the signer's test, the outcome under given pads, and the outcome if the test fails. -/
structure Step3 (G : Setup) (β : Type) where (d : Transcript G) (holds : Prop) (sent : (Party G → Vals) → β × GameState G) (silent : β × GameState G)
variable [Bad]
/-- New pads for the transcript d. -/
def freshPads (d : Transcript G) : X (Party G → Vals) := (padAmong · (d.task.signers \ G.corrupt)) <$> sample (unif (Table G))
/-- The end of a move in the static game. -/
def lateEnd (P : PadList G) : β × GameState G ⊕ Step3 G β → X (β × GameState G)
  | .inl r => pure (put P r)
  | .inr u => if u.holds then (fun v => put ((u.d, v) :: P) (u.sent v)) <$> (P.lookup u.d).elim (freshPads u.d) pure else pure (put P u.silent)
/-- The end of a move in the game with early pads. -/
def earlyEnd (P : PadList G) : β × GameState G ⊕ Step3 G β → X (β × GameState G)
  | .inl r => pure (put P r)
  | .inr u => (fun y : (Party G → Vals) × PadList G => put y.2 (if u.holds then u.sent y.1 else u.silent)) <$>
      (P.lookup u.d).elim ((fun v => (v, P ++ [(u.d, v)])) <$> freshPads u.d) fun v => pure (v, P)
theorem settle_ends (w : World G) (c x) (p : PostCommit G Unit) (s : State G) : ∃ pre : X (Response G × GameState G ⊕ Step3 G (Response G)), ∀ P,
    (fun r => (r.1, w, r.2)) <$> State.fastSettle realHooks c x p (repad P s) = pre >>= lateEnd P ∧
    (fun r => (r.1, w, r.2)) <$> State.fastSettle earlyHooks c x p (repad P s) = pre >>= earlyEnd P := by
  induction p generalizing s with
  | done b => exact ⟨pure (.inl (.quiet, w, s)), fun _ => ⟨rfl, rfl⟩⟩
  | fail => exact ⟨pure (.inl (.quiet, w, s)), fun _ => ⟨rfl, rfl⟩⟩
  | ask y k ih =>
    simp only [State.fastSettle, show ∀ P, (repad P s).runs = s.runs from fun _ => rfl]
    cases s.runs[c]? with
    | none => exact ⟨pure (.inl (.quiet, w, s)), fun _ => ⟨rfl, rfl⟩⟩
    | some a =>
      choose f hf using fun r : y.Ans × State G => ih r.1 r.2
      refine ⟨State.serve s a y >>= f, fun P => ⟨?_, ?_⟩⟩
      all_goals
        show _ <$> (State.serve (repad P s) a y >>= _) = _
        rw [(blind_serve a y).repad, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc]
      exacts [bind_congr fun r => (hf r P).1, bind_congr fun r => (hf r P).2]
  | send f k ih =>
    simp only [State.fastSettle, show ∀ P, (repad P s).runs = s.runs from fun _ => rfl]
    cases s.runs[c]? with
    | none => exact ⟨pure (.inl (.quiet, w, s)), fun _ => ⟨rfl, rfl⟩⟩
    | some a =>
      let out (r : Vals × State G) : Response G × GameState G := (.sent { sum := r.1 }, w, { r.2 with
        runs := r.2.runs.set c { a with log := (f, { sum := r.1 }) :: a.log }, fast.waits := (c, k) :: r.2.fast.waits })
      refine ⟨pure (.inr ⟨a.transcript, f.holds (s.last a), fun v =>
        out (s.formed a f ((f.body (additiveShares a.transcript.task a.party a.own.2)).sum + v a.party + x)), out (0, s)⟩), fun P => ⟨?_, ?_⟩⟩
      · simp only [Option.elim_some, pure_bind, lateEnd, realHooks, State.padded, show (repad P s).last a = s.last a from rfl,
          show (repad P s).fast.pads = P from rfl]
        split_ifs
        · cases P.lookup a.transcript
          · simp only [Option.elim_none, freshPads, bind_pure_comp, Functor.map_map]; rfl
          · rfl
        · rfl
      · simp only [Option.elim_some, pure_bind, earlyEnd, earlyHooks, show (repad P s).fast.pads = P from rfl]
        cases P.lookup a.transcript
        · simp only [Option.elim_none, freshPads, bind_pure_comp, Functor.map_map]
          refine map_congr fun π => ?_
          by_cases h : f.holds (s.last a)
          · rw [if_pos h, if_pos (by exact h)]; rfl
          · rw [if_neg h, if_neg (by exact h)]; rfl
        · simp only [Option.elim_some, pure_bind, map_pure]
          by_cases h : f.holds (s.last a)
          · rw [if_pos h, if_pos (by exact h)]; rfl
          · rw [if_neg h, if_neg (by exact h)]; rfl
theorem host_repad {x : Move G} (six : Six x) (P) (y : GameState G) : host real x (padded P y) = put P <$> host real x y := by
  have run (hp : Blind (answer Task.plan real x y.1)) : host real x (padded P y) = put P <$> host real x y := by
    simp only [host]
    rw [show (answer Task.plan real x (padded P y).1).run (padded P y).2 = _ from hp.repad P y.2]
    simp only [Functor.map_map]; rfl
  cases x with
  | look => rfl
  | abort c => exact run (by simp only [answer]; split <;> exact .pure _)
  | reply c r p => exact run (blind_reply _ _ _ _)
  | start j t =>
    refine run ?_
    simp only [answer]
    refine .bind (blind_takes _ _) fun b => ?_
    split
    · exact blind_pre _ _ _ _
    · exact .pure _
  | online x =>
    cases x with
    | ora o => rfl
    | look => rfl
    | next c r p => exact run (.map _ (blind_next _ _ _))
    | fastSign => exact six.elim
    | fastNext => exact six.elim
    | peek c r => simp only [online_with, peek_does, Functor.map_map]; rfl
    | sign c ts msg =>
      simp only [online_with, State.answer, padded, show (repad P y.2).runs = y.2.runs from rfl, show (repad P y.2).attemptsSpent = y.2.attemptsSpent from rfl]
      repeat' split
      all_goals first | rfl | skip
      all_goals
        rw [Functor.map_map]
        refine (congrArg _ ((blind_settle _ _).repad P { y.2 with runs := _, attemptsSpent := _ })).trans ?_
        rw [Functor.map_map]; rfl
/-- Each move has a part that reads no pads, and then the two games end it in their ways. -/
theorem host_ends (x : Move G) (y : GameState G) : ∃ pre : X (x.Reply × GameState G ⊕ Step3 G x.Reply), ∀ P,
    host real x (padded P y) = pre >>= lateEnd P ∧ host early x (padded P y) = pre >>= earlyEnd P := by
  by_cases six : Six x
  · refine ⟨.inl <$> host real x y, fun P => ?_⟩
    rw [show host early x _ = _ from host_six _ six _, host_repad six, bind_map_left, bind_map_left, map_eq_pure_bind]
    exact ⟨rfl, rfl⟩
  have quiet : ∃ pre : X (Response G × GameState G ⊕ Step3 G (Response G)), ∀ P,
      (fun r => (r.1, y.1, r.2)) <$> (pure (.quiet, repad P y.2) : X _) = pre >>= lateEnd P ∧
      (fun r => (r.1, y.1, r.2)) <$> (pure (.quiet, repad P y.2) : X _) = pre >>= earlyEnd P := ⟨pure (.inl (.quiet, y)), fun _ => ⟨rfl, rfl⟩⟩
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | ⟨c, ts, msg, x⟩ | ⟨c, r, x⟩ | _)
  all_goals first | exact (six trivial).elim | skip
  · simp only [online_with, State.answer, padded, show ∀ P, (repad P y.2).runs = y.2.runs from fun _ => rfl,
      show ∀ P, (repad P y.2).attemptsSpent = y.2.attemptsSpent from fun _ => rfl]
    rcases y.2.runs[c]? with _ | ⟨j, d, own, log, wait, _ | _ | pool⟩
    iterate 3 exact quiet
    dsimp only
    split_ifs
    all_goals first | exact quiet | exact settle_ends y.1 _ _ _ { y.2 with runs := _, attemptsSpent := _ }
  · simp only [online_with, State.answer, padded, show ∀ P, (repad P y.2).runs = y.2.runs from fun _ => rfl,
      show ∀ P, (repad P y.2).fast.waits = y.2.fast.waits from fun _ => rfl]
    cases y.2.runs[c]? <;> cases y.2.fast.waits.lookup c
    iterate 3 exact quiet
    exact settle_ends y.1 _ _ _ { y.2 with runs := _, fast.waits := _ }
omit [Bad] in
theorem lookup_snoc (P : PadList G) (d e : Transcript G) (v) : (P ++ [(d, v)]).lookup e = (P.lookup e).or (if e = d then some v else none) := by
  rw [List.lookup_append]
  by_cases h : e = d
  · simp [h]
  · simp [h, List.lookup_cons, beq_false_of_ne h]
omit [Bad] in
theorem lookup_cons' (P : PadList G) (d e : Transcript G) (v) : ((d, v) :: P).lookup e = if e = d then some v else P.lookup e := by
  by_cases h : e = d
  · simp [h]
  · simp [h, List.lookup_cons, beq_false_of_ne h]
omit [Bad] in
theorem lazy_mix {δ : Type} (ν) (ρ : PMF δ) {F : δ → β → X γ} {H : β → X γ} (h : ∀ b T, (ρ.bind fun π => lazy ν (F π b) T) = lazy ν (H b) T) :
    ∀ (p : X β) T, (ρ.bind fun π => lazy ν (p >>= F π) T) = lazy ν (p >>= H) T
  | .ret b, T => h b T
  | .draw q k, T => (PMF.bind_comm ..).trans (congrArg q.bind (funext fun b => lazy_mix ν ρ h (k b) T))
  | .ask z k, T => by
    show (ρ.bind fun π => lazy ν (.ask z fun v => k v >>= F π) T) = lazy ν (.ask z fun v => k v >>= H) T
    simp only [lazy]
    cases T z
    · exact (PMF.bind_comm ..).trans (congrArg (ν z).bind (funext fun v => lazy_mix ν ρ h (k v) _))
    · exact lazy_mix ν ρ h (k _) T
omit [Bad] in
theorem lazy_congr (ν) {F H : β → X γ} (h : ∀ b T, lazy ν (F b) T = lazy ν (H b) T) (p : X β) (T) : lazy ν (p >>= F) T = lazy ν (p >>= H) T := by
  have := lazy_mix ν (PMF.pure ()) (F := fun _ => F) (H := H) (fun b T => by rw [PMF.pure_bind, h]) p T
  rwa [PMF.pure_bind] at this
variable {last : α → State G → X Bool} (hl : ∀ o s P, last o (repad P s) = last o s)
/-- The rest of a game from the state y with the pads P. -/
abbrev restOf (μ : Mode G (StateT (State G) X)) (last : α → State G → X Bool) (A : Prog (Move G) Move.Reply α) (y : GameState G) (P : PadList G) : X Bool :=
  A.serve (host μ) (padded P y) >>= fun r => last r.1 r.2.2
omit [Bad] in
theorem padded_put (P) (r : β × GameState G) : (put P r).2 = padded P r.2 := rfl
theorem rest_ask (μ) (x : Move G) (k : x.Reply → Prog (Move G) Move.Reply α) (y P) :
    restOf μ last (.ask x k) y P = host μ x (padded P y) >>= fun r => (k r.1).serve (host μ) r.2 >>= fun r => last r.1 r.2.2 :=
  LawfulMonad.bind_assoc (host μ x (padded P y)) _ _
include hl
theorem late_same : ∀ (A : Prog (Move G) Move.Reply α) y {P P' : PadList G}, (∀ d, P.lookup d = P'.lookup d) → restOf real last A y P = restOf real last A y P'
  | .ret a, y, _, _, _ => (hl a y.2 _).trans (hl a y.2 _).symm
  | .draw p k, y, _, _, h => congrArg (Prog.draw p) (funext fun b => late_same (k b) y h)
  | .ask x k, y, P, P', h => by
    obtain ⟨pre, e⟩ := host_ends x y
    rw [rest_ask, rest_ask, (e P).1, (e P').1, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine bind_congr fun u => ?_
    rcases u with r | u
    · exact late_same (k r.1) r.2 h
    · simp only [lateEnd, h]
      split_ifs
      · rw [bind_map_left, bind_map_left]
        exact bind_congr fun v => late_same (k _) _ fun d => by rw [lookup_cons', lookup_cons', h]
      · exact late_same (k _) _ h
theorem late_mix (ν) (d : Transcript G) : ∀ (A : Prog (Move G) Move.Reply α) y (P : PadList G) T, P.lookup d = none →
    ((unif (Table G)).bind fun π => lazy ν (restOf real last A y (P ++ [(d, padAmong π (d.task.signers \ G.corrupt))])) T) = lazy ν (restOf real last A y P) T
  | .ret a, y, P, T, _ => by
    have e (P) : restOf real last (.ret a) y P = last a y.2 := hl a y.2 P
    simp only [e, PMF.bind_const]
  | .draw p k, y, P, T, h => (PMF.bind_comm ..).trans (congrArg p.bind (funext fun b => late_mix ν d (k b) y P T h))
  | .ask x k, y, P, T, h => by
    obtain ⟨pre, e⟩ := host_ends x y
    simp only [rest_ask, (e _).1, LawfulMonad.bind_assoc]
    refine lazy_mix ν _ (fun u T => ?_) pre T
    rcases u with r | u
    · exact late_mix ν d (k r.1) r.2 P T h
    · simp only [lateEnd]
      split_ifs
      · simp only [bind_map_left, lookup_snoc]
        by_cases c : u.d = d
        · subst c
          simp only [h, if_true, Option.none_or, Option.elim_some, Option.elim_none, pure_bind, freshPads, bind_map_left]
          refine congrArg (unif (Table G)).bind (funext fun π => congrArg (lazy ν · T) (late_same hl (k _) _ fun e => ?_))
          rw [lookup_cons', lookup_cons', lookup_snoc]
          split_ifs <;> simp
        · simp only [c, if_false, Option.or_none]
          exact lazy_mix ν _ (fun v T => late_mix ν d (k _) _ ((u.d, v) :: P) T (by rw [lookup_cons', if_neg (Ne.symm c), h])) _ T
      · exact late_mix ν d (k _) _ P T h
theorem early_late (ν) : ∀ (A : Prog (Move G) Move.Reply α) y {P P' : PadList G} T, (∀ d, P.lookup d = P'.lookup d) →
    lazy ν (restOf early last A y P') T = lazy ν (restOf real last A y P) T
  | .ret a, y, _, _, T, _ => congrArg (lazy ν · T) ((hl a y.2 _).trans (hl a y.2 _).symm)
  | .draw p k, y, _, _, T, h => congrArg p.bind (funext fun b => early_late ν (k b) y T h)
  | .ask x k, y, P, P', T, h => by
    obtain ⟨pre, e⟩ := host_ends x y
    rw [rest_ask, rest_ask, (e P).1, (e P').2, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    refine lazy_congr ν (fun u T => ?_) pre T
    rcases u with r | u
    · exact early_late ν (k r.1) r.2 T h
    · simp only [lateEnd, earlyEnd, ← h, bind_map_left]
      cases c : P.lookup u.d with
      | some v =>
        split_ifs
        · exact early_late ν (k _) _ T fun e => by rw [lookup_cons', ← h]; split_ifs with q; exacts [q ▸ c.symm, rfl]
        · exact early_late ν (k _) _ T h
      | none =>
        simp only [Option.elim_none, freshPads, bind_map_left]
        split_ifs
        · simp only [bind_map_left]
          exact congrArg (unif (Table G)).bind (funext fun π => early_late ν (k _) _ T fun e => by
            rw [lookup_cons', lookup_snoc, ← h]; split_ifs with q; exacts [by rw [q, c]; rfl, Option.or_none.symm])
        · exact (congrArg (unif (Table G)).bind (funext fun π => early_late ν (k _) _ T fun e => by rw [lookup_snoc, lookup_snoc, h])).trans
            (late_mix hl ν u.d (k _) _ P T c)
theorem early_chance (A : Adversary G α) : (earlyGame last).chance A = (game last).chance A := by
  rw [Hop.chance_eq, Hop.chance_eq]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  simp only [Game.play, earlyGame, game, Game.on, Hop.raise_lower, Hop.play]
  exact early_late hl _ (A ()) GameState.init (P := []) (P' := []) _ fun _ => rfl
omit hl
theorem wins_repad (onMu : Bool) (o : Win) (s : State G) (P) : adversaryWins onMu o (repad P s) = adversaryWins onMu o s := by cases o <;> rfl
omit [Bad] in
theorem early_pads : EarlyPads := fun _ C A onMu => letI := Bad.of C; early_chance (wins_repad onMu) A

/-- On each path of the game with early pads each move is plain. -/
def PlainEarly : Prog (Move G) Move.Reply α → GameState G → Prop
  | .ret _, _ => True
  | .draw _ k, y => ∀ b, PlainEarly (k b) y
  | .ask x k, y => Plain y x ∧ Leaves (fun r => PlainEarly (k r.1) r.2) (host early x y)
/-- P' holds the pads of P, and further pads that streams give. -/
def Ahead (P P' : PadList G) : Prop := ∀ d, P'.lookup d = P.lookup d ∨ P.lookup d = none ∧ ∃ π, P'.lookup d = some (padAmong π (d.task.signers \ G.corrupt))
theorem plain_pads (x : Move G) (y : GameState G) (P P') (h : Plain (padded P y) x) : Plain (padded P' y) x := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> exact h
theorem plain_early : ∀ (A : Prog (Move G) Move.Reply α) y {P P' : PadList G}, Ahead P P' → PlainOn A (padded P y) → PlainEarly A (padded P' y)
  | .ret _, _, _, _, _, _ => trivial
  | .draw _ k, y, _, _, h, l => fun b => plain_early (k b) y h (l b)
  | .ask x k, y, P, P', h, l => by
    obtain ⟨pre, e⟩ := host_ends x y
    refine ⟨plain_pads x y P P' l.1, ?_⟩
    have l₂ : Leaves (fun r => PlainOn (k r.1) r.2) (host real x (padded P y)) := l.2
    rw [(e P).1] at l₂
    rw [(e P').2]
    refine leaves_bind (fun u m => ?_) (leaves_of_bind l₂)
    rcases u with r | u
    · exact plain_early (k r.1) r.2 h m
    · simp only [lateEnd, earlyEnd] at m ⊢
      have snoc (π) (c : P'.lookup u.d = none) : Ahead P (P' ++ [(u.d, padAmong π (u.d.task.signers \ G.corrupt))]) := fun d => by
        rw [lookup_snoc]
        split_ifs with q
        · subst q; exact .inr ⟨(h _).elim (fun v => v ▸ c) (·.1), π, by rw [c]; rfl⟩
        · rw [Option.or_none]; exact h d
      have cons {Q : PadList G} {v} (a : Ahead P Q) (c : Q.lookup u.d = some v) : Ahead ((u.d, v) :: P) Q := fun d => by
        rw [lookup_cons']
        split_ifs with q
        · exact .inl (q ▸ c)
        · exact a d
      split_ifs at m ⊢
      · rcases h u.d with c | ⟨c, π, c'⟩
        · rw [c]
          cases q : P.lookup u.d with
          | some v => rw [q] at m; exact plain_early (k _) _ (cons h (c.trans q)) m
          | none =>
            rw [q] at m
            exact fun π => plain_early (k _) _ (cons (snoc π (c.trans q)) (by rw [lookup_snoc, c, q, if_pos rfl]; rfl)) (m π)
        · rw [c] at m; rw [c']
          exact plain_early (k _) _ (cons h c') (m π)
      · cases q : P'.lookup u.d with
        | some v => exact plain_early (k _) _ h m
        | none => exact fun π => plain_early (k _) _ (snoc π q) m
end MoulinHelped.Adaptive.Witness
