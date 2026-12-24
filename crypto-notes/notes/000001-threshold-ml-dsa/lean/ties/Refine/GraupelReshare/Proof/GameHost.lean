import Refine.GraupelReshare.Proof.GameRel
import Refine.Graupel.Proof.GameHost
/-! # The two games at a fixed table: their hosts, and the link of their states -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel
  Refine.GraupelFhe Finset Function
namespace Deployment
variable (D : Deployment) (W : Tables)
open Refine.Graupel.Deployment (fixed_map')
abbrev rules := Reshare.model (kem := D.M.kem) D.F

/-! ## The model's step draws at most a seed -/
section
variable {E : Evaluator} {L : Line} {α : Type}
theorem noDraw_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x)) (hf : ∀ x, NoDraw (f x))
    {p : Prog Q R α} (hp : NoDraw p) : NoDraw (p.via f) := by
  induction p with
  | ret a => trivial
  | draw _ _ _ => exact hp.elim
  | ask x k ih => exact noDraw_bind (hf x) fun a => ih a (hp a)
theorem atMost_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} (f : (x : Q) → Prog Q' R' (R x)) (hf : ∀ x, NoDraw (f x))
    {p : Prog Q R α} (hp : AtMostSeed p) : AtMostSeed (p.via f) := by
  induction p with
  | ret a => trivial
  | draw d k _ => obtain ⟨h, hd, hk⟩ := hp; exact ⟨h, hd, fun b => noDraw_via f hf (hk b)⟩
  | ask x k ih => exact atMost_bind (hf x) fun a => ih a (hp a)
theorem atMost_map {Q β : Type} {R : Q → Type} (f : α → β) {p : Prog Q R α} (hp : AtMostSeed p) : AtMostSeed (f <$> p) := by
  induction p with
  | ret a => trivial
  | draw d k _ => obtain ⟨h, hd, hk⟩ := hp; exact ⟨h, hd, fun b => noDraw_map f (hk b)⟩
  | ask x k ih => exact fun a => ih a (hp a)
theorem noDraw_keys (x : KeyCall L Capsule) : NoDraw (keys (E := E) x) := noDraw_call _
theorem noDraw_digestOf (x : RunInput L) : NoDraw (digestOf (E := E) (CT := Capsule) x) := noDraw_call _
theorem noDraw_whenever {n : ℕ} (p : Fin n → Prop) (f : Fin n → Reshare.Steps E L Capsule α) (hf : ∀ k, NoDraw (f k)) :
    NoDraw (whenever p f) := noDraw_each n fun k => noDraw_ite (noDraw_map _ (hf k)) trivial
theorem noDraw_tags (o : Role L) (r P rid n v) : NoDraw (Role.tags (E := E) (CT := Capsule) r o P rid n v) :=
  noDraw_whenever _ _ fun _ => noDraw_keys _
theorem noDraw_heard (o : Role L) (r P rid n v t) : NoDraw (Role.heard (E := E) (CT := Capsule) r o P rid n v t) :=
  noDraw_map _ (noDraw_whenever _ _ fun _ => noDraw_keys _)
theorem noDraw_advance (c : Core E L) (r : ℕ) (x : Msg Capsule) : NoDraw (Reshare.advance c r x) := by
  unfold Reshare.advance
  split
  · exact noDraw_ite (noDraw_bind (noDraw_digestOf _) fun _ => noDraw_bind (noDraw_each _ fun k => by
      cases ‹Number → Option Capsule› k; exacts [trivial, noDraw_keys _]) fun _ => noDraw_map _ (noDraw_tags ..)) trivial
  · exact noDraw_ite trivial (noDraw_bind (noDraw_heard ..) fun _ => noDraw_ite (noDraw_bind (noDraw_keys _) fun _ =>
      noDraw_bind (noDraw_whenever _ _ fun _ => noDraw_keys _) fun _ => noDraw_map _ (noDraw_tags ..)) trivial)
  · exact noDraw_ite (noDraw_bind (noDraw_heard ..) fun _ => noDraw_ite (noDraw_bind (noDraw_whenever _ _ fun _ => noDraw_keys _)
      fun _ => noDraw_bind (noDraw_keys _) fun _ => trivial) trivial) trivial
  · exact noDraw_ite (noDraw_bind (noDraw_digestOf _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
      noDraw_map _ (noDraw_tags ..)) trivial
  · exact noDraw_bind (noDraw_heard ..) fun _ => noDraw_ite trivial trivial
  · exact noDraw_ite (noDraw_bind (noDraw_digestOf _) fun _ => noDraw_bind (noDraw_keys _) fun _ =>
      noDraw_bind (noDraw_digestOf _) fun _ => noDraw_map _ (noDraw_tags ..)) trivial
  · trivial
theorem atMost_core (c : Core E L) (r : ℕ) (x : Command (Reshare.types L Capsule) ⊕ Input ⊕ Msg Capsule) :
    AtMostSeed (c.step r x) := by
  unfold Core.step
  split
  · trivial
  · cases c.held
    · trivial
    · exact atMost_map _ (atMost_via _ (fun y => by cases y <;> exact noDraw_call _) (atMost_step ..))
  · refine atMost_ite ?_ trivial
    cases c.role _
    · trivial
    · exact atMost_map _ (atMost_seed fun _ => noDraw_bind (noDraw_digestOf _) fun _ => noDraw_bind (noDraw_keys _) fun _ =>
        noDraw_bind (noDraw_whenever _ _ fun _ => noDraw_keys _) fun _ => trivial)
  · exact Refine.Graupel.NoDraw.atMost (noDraw_map _ (noDraw_advance ..))
end
section
variable {α : Type} (ek : Seat D.L → Capsule) (i : Party)
theorem served_noDraw {p : Reshare.Steps D.E D.L Capsule α} (hp : NoDraw p) (g : Reshare.Ring D.M.kem) :
    NoDraw (p.serve (answer (kem := D.M.kem) D.F ek i) g) := by
  induction p generalizing g with
  | ret a => trivial
  | draw _ _ _ => exact hp.elim
  | ask x k ih => cases x <;> first | exact fun a => ih a (hp a) _ | exact ih _ (hp _) _
theorem fixed_noDraw {Q : Type} {R : Q → Type} (g : (x : Q) → R x) {p : Prog Q R α} (hp : NoDraw p) (s : Seed) :
    Common.fixed g p = .pure (value g s p) := by
  induction p with
  | ret a => rfl
  | draw _ _ _ => exact hp.elim
  | ask x k ih => exact ih _ (hp _)
theorem fixed_served {p : Reshare.Steps D.E D.L Capsule α} (hp : AtMostSeed p) (g : Reshare.Ring D.M.kem) :
    Common.fixed W (p.serve (answer (kem := D.M.kem) D.F ek i) g) =
      (unif Seed).map fun s => value W s (p.serve (answer (kem := D.M.kem) D.F ek i) g) := by
  induction p generalizing g with
  | ret a => exact (PMF.map_const _ _).symm
  | draw d k ih =>
    obtain ⟨h, hd, hk⟩ := hp
    subst h
    simp only at hd
    subst hd
    show (unif Seed).bind (fun b => Common.fixed W ((k b).serve _ g)) = _
    rw [PMF.map]
    congr 1; funext s
    rw [fixed_noDraw W (D.served_noDraw ek i (hk s) g) s]
    exact congrArg PMF.pure (by show _ = value W s (Prog.draw _ fun b => (k b).serve _ g); simp [value])
  | ask x k ih => cases x <;> exact ih _ (hp _) _
end
/-- The game's step of the model at a fixed table. -/
theorem fixed_scheme_step (bad : Seat D.L → Prop) (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Input ⊕ Msg Capsule)
    (s : D.model.State) (c : D.model.Coins) (u : D.model.Shared) :
    Common.fixed W (((D.model.step i r x c s).serve (D.model.link bad i) u)) =
      (unif Seed).map fun seed => (D.modelStep W s r x seed, u) := by
  have hl : ∀ {α : Type} (q : Prog Oracles Oracles.Ans α) (u : D.model.Shared),
      (onOracles (Ask := D.model.Ask) (Ans := D.model.Ans) q).serve (D.model.link bad i) u = (·, u) <$> q := by
    intro α q u
    induction q with
    | ret a => rfl
    | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  refine (congrArg (Common.fixed W) (hl _ _)).trans ((fixed_map' W _ _).trans ?_)
  refine (congrArg (PMF.map _) ((fixed_map' W _ _).trans
    (congrArg (PMF.map _) (D.fixed_served W _ _ (atMost_core s.1 r x) _)))).trans ?_
  exact (PMF.map_comp _ _ _).trans (PMF.map_comp _ _ _)

variable {D} in
/-- The commands of a log, newest first. -/
def commandsOf {S : Scheme D.τ Oracles Oracles.Ans} (w : Log S) : List (Command D.τ) :=
  w.events.filterMap fun | .step _ _ (.inl c) .. => some c | _ => none
variable {D} in
/-- The command that the relay passes in place of one that a crate does not take. -/
def dummy : Command D.τ := .other (.inr (∅, 0))
variable {D} in
/-- The relay passes no message of the run on. -/
def Record.Dead (w : D.Record) (s : Seat D.L) (r : ℕ) : Prop := (w.sign s.1).run s.2 r = .idle ∧ w.runs s r = none
variable {D} in
abbrev Record.corrupt (w : D.Record) (s : Seat D.L) : Prop := (w.sign s.1).corrupt s.2
/-- The states of the two games and the relay's record. -/
structure Link (gC : Config (D.schemeWith (D.step W))) (w : D.Record) (gM : Config D.model) : Prop where
  pub : gC.log.pub = gM.log.pub
  corruptC : ∀ i, gC.log.Corrupt i ↔ w.corrupt i
  corruptM : ∀ i, gM.log.Corrupt i ↔ w.corrupt i
  commands : w.commands = commandsOf gC.log
  capped : D.Capped w.commands
  modelCommands : List.Forall₂ (fun c c' => c' = c ∨ c' = dummy) (commandsOf gC.log) (commandsOf gM.log)
  started : ∀ i r, (∃ c, gC.log.Started i r c) ↔ (∃ c, gM.log.Started i r c)
  startedM : ∀ i r c, gM.log.Started i r c → gC.log.Started i r c ∨ c = dummy
  startedC : ∀ i r c, gC.log.Started i r c → gM.log.Started i r c ∨ (∀ y, ¬ gC.log.Noted i r y) ∧ w.Dead i r
  noted : ∀ i r y, gC.log.Noted i r y ↔ gM.log.Noted i r y
  notedStarted : ∀ i r y, gC.log.Noted i r y → ∃ c, gC.log.Started i r c
  parties : ∀ i, ¬ w.corrupt i → D.SeatRel W i (gC.state i) (gM.state i) w fun r => ∃ c, gC.log.Started i r c
  second : ∀ i r o y, .step i r (.inr (.inl (.openers o))) (.inl (.valueShares y)) [] ∈ gM.log.events →
    ∃ m, .step i r (.inr (.bytes (byParty o))) (some m) [] ∈ gC.log.events
  last : ∀ i r v y, .step i r (.inr (.inl (.values v))) (.inl (.responseShares y)) [] ∈ gM.log.events →
    w.Dead i r ∧ ∃ c, gC.log.Started i r c
  both : ∀ i r o y v y', .step i r (.inr (.inl (.openers o))) (.inl (.valueShares y)) [] ∈ gM.log.events →
    .step i r (.inr (.inl (.values v))) (.inl (.responseShares y')) [] ∈ gM.log.events → ∃ m m', List.Sublist
      [.step i r (.inr (.bytes (valuesBytes v))) (some m') [], .step i r (.inr (.bytes (byParty o))) (some m) []] gC.log.events

/-- The host of the game on the crates' calls, at the table W. -/
def hostC : (x : D.Moves) → Config (D.schemeWith (D.step W)) → PMF (x.Reply × Config (D.schemeWith (D.step W))) :=
  fun x g => Common.fixed W (((D.pass (D.step W) x).serve (D.modelWith (D.step W)).answer g))
/-- The relay and the model's game together, at the table W. -/
def hostM : (x : D.Moves) → D.Record × Config D.model → PMF (x.Reply × (D.Record × Config D.model)) :=
  fun x u => Common.fixed W ((fun r => (r.1.1, r.1.2, r.2)) <$> (D.host x u.1).serve D.rules.answer u.2)
theorem hostC_corrupt (i : Seat D.L) (g : Config (D.schemeWith (D.step W))) :
    D.hostC W (.corrupt i) g = .pure (none, g) := by
  simp [hostC, pass, Model.answer, modelWith]
set_option maxRecDepth 8000 in
/-- The machine's step in the game on the crate's calls. -/
theorem hostC_step (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Sent) (g : Config (D.schemeWith (D.step W))) :
    D.hostC W (.step i r x) g =
      if ¬ g.log.Corrupt i ∧ (D.modelWith (D.step W)).allows g.log i r x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i r t)
      then (unif Seed).map fun seed => let y := D.step W i r x seed (g.state i)
        (some y.1, ⟨g.log.add (.step i r x y.1.1 y.1.2), update g.state i y.2, g.shared⟩)
      else .pure (none, g) := by
  unfold hostC pass
  simp only [serve_call, Model.answer]
  split_ifs with hg
  · show (unif Seed).bind _ = _
    rw [PMF.map]
    exact congrArg (PMF.bind (unif Seed)) (funext fun seed => by
      dsimp only [Function.comp]
      simp only [Prog.bind, serve_pure, Common.Threshold.Witness.fixed_bind, fixed_pure, PMF.pure_bind]
      congr
      exact Subsingleton.elim _ _)
  · rfl

/-- The model's step in its game. -/
theorem answerM_pos (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Input ⊕ Msg Capsule) (g : Config D.model)
    (hg : ¬ g.log.Corrupt i ∧ D.rules.allows g.log i r x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i r t)) :
    Common.fixed W (D.rules.answer (.step i r x) g) =
      (unif Seed).map fun seed => let y := D.modelStep W (g.state i) r x seed
        (some y.1, ⟨g.log.add (.step i r x y.1.1 y.1.2), update g.state i y.2, g.shared⟩) := by
  simp only [Model.answer]
  split_ifs with h1
  · show (PMF.pure ()).bind _ = _
    refine (PMF.pure_bind _ _).trans ?_
    refine (Common.Threshold.Witness.fixed_bind W _ _).trans ?_
    refine (PMF.pure_bind _ _).trans ?_
    refine (Common.Threshold.Witness.fixed_bind W _ _).trans ?_
    erw [D.fixed_scheme_step W _ i r x]
    refine (PMF.bind_map _ _ _).trans ?_
    refine congrArg (PMF.bind (unif Seed)) (funext fun seed => ?_)
    show PMF.pure _ = PMF.pure _
    congr
    exact Subsingleton.elim _ _
  · exact absurd hg h1
theorem answerM_neg (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Input ⊕ Msg Capsule) (g : Config D.model)
    (hg : ¬ (¬ g.log.Corrupt i ∧ D.rules.allows g.log i r x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i r t))) :
    Common.fixed W (D.rules.answer (.step i r x) g) = .pure (none, g) := by
  simp only [Model.answer]
  split_ifs with h1
  · exact absurd h1 hg
  · rfl

/-- The relay acts as act says. -/
theorem host_act (s : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Sent) (w : D.Record) : D.host (.step s r x) w = match act w s r x with
    | .refuse => pure (none, w)
    | .silent w' => pure (some (none, []), w')
    | .forward y next => (fun z => (z.map fun z => (told ((w.sign s.1).run s.2 r).signers z.1, z.2), z.elim w fun z => next z.1)) <$>
        call (Q := Move D.model) (R := Move.Reply) (.step s r y) := by
  unfold host act
  rcases x with c | x
  · dsimp only; split_ifs <;> rfl
  · dsimp only
    split_ifs
    · rfl
    rcases x with y | _ | h <;> rcases w.runs s r with _ | ⟨q, me, round⟩ <;> dsimp only
    · split_ifs <;> rfl
    · split_ifs
      · rfl
      · cases some' (D.Due q me y round) <;> rfl
    all_goals rfl

/-! ## Logs -/
section
variable {D} {S : Scheme D.τ Oracles Oracles.Ans} (w : Log S) (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ S.In) (o : S.Out)
  (n : List (Note D.τ))
theorem corrupt_add (j : Seat D.L) : (w.add (.step i r x o n)).Corrupt j ↔ w.Corrupt j := by simp [Log.Corrupt, Log.add]
theorem started_add (j : Seat D.L) (q : ℕ) (c : Command D.τ) :
    (w.add (.step i r x o n)).Started j q c ↔ (j = i ∧ q = r ∧ x = .inl c) ∨ w.Started j q c := by
  simp only [Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨o', n', ⟨rfl, rfl, rfl, -, -⟩ | h⟩
    exacts [.inl ⟨rfl, rfl, rfl⟩, .inr ⟨o', n', h⟩]
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨o', n', h⟩)
    exacts [⟨o, n, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩, ⟨o', n', .inr h⟩]
theorem noted_add (j : Seat D.L) (q : ℕ) (y : Note D.τ) :
    (w.add (.step i r x o n)).Noted j q y ↔ (j = i ∧ q = r ∧ y ∈ n) ∨ w.Noted j q y := by
  simp only [Log.Noted, Log.add, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨x', o', n', ⟨rfl, rfl, -, -, rfl⟩ | h, hy⟩
    exacts [.inl ⟨rfl, rfl, hy⟩, .inr ⟨x', o', n', h, hy⟩]
  · rintro (⟨rfl, rfl, hy⟩ | ⟨x', o', n', h, hy⟩)
    exacts [⟨x, o, n, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩, hy⟩, ⟨x', o', n', .inr h, hy⟩]
theorem commandsOf_add : commandsOf (w.add (.step i r x o n)) = x.getLeft?.toList ++ commandsOf w := by
  cases x <;> simp [commandsOf, Log.add]
theorem mem_commandsOf (c : Command D.τ) : c ∈ commandsOf w ↔ ∃ j q, w.Started j q c := by
  simp only [commandsOf, List.mem_filterMap, Log.Started]
  constructor
  · rintro ⟨e, he, h⟩
    rcases e with ⟨j, q, c' | y, o', n'⟩ | j <;> simp at h
    exact ⟨j, q, o', n', h ▸ he⟩
  · rintro ⟨j, q, o', n', he⟩
    exact ⟨_, he, rfl⟩
end

/-! ## The caps -/
theorem capped_of {l l' : List (Command D.τ)} (h : List.Forall₂ (fun c c' => c' = c ∨ c' = dummy) l l') (hc : D.Capped l) :
    D.Capped l' := by
  have sum (f : Command D.τ → ℕ) (hf : f dummy = 0) : (l'.map f).sum ≤ (l.map f).sum := by
    clear hc
    induction h with
    | nil => rfl
    | cons e _ ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Nat.add_le_add ?_ ih
      rcases e with rfl | rfl
      exacts [le_rfl, hf ▸ Nat.zero_le _]
  refine ⟨(sum _ rfl).trans hc.1, le_trans (Set.ncard_le_ncard ?_ (Set.toFinite _)) hc.2.1, (sum _ rfl).trans hc.2.2⟩
  rintro x ⟨q, I, hq, rest⟩
  refine ⟨q, I, ?_, rest⟩
  clear hc sum
  induction h with
  | nil => exact hq
  | cons e _ ih =>
    rcases List.mem_cons.1 hq with hq | hq
    · rcases e with rfl | rfl
      · exact List.mem_cons.2 (.inl hq)
      · simp [dummy] at hq
    · exact List.mem_cons_of_mem _ (ih hq)
theorem allows_of (w : Log D.model) (i : Seat D.L) (r : ℕ) (x : Command D.τ ⊕ Input ⊕ Msg Capsule)
    (h : D.Capped (x.getLeft?.toList ++ commandsOf w)) : D.rules.allows w i r x := by
  replace h : D.Capped (commandsOf (w.add (.step i r x (Sum.inr Reply.refused) []))) :=
    (commandsOf_add (S := D.model) w i r x (Sum.inr Reply.refused) []).symm ▸ h
  show Reshare.blocks _ ≤ _ ∧ (Reshare.attempts _).ncard ≤ _ ∧ Reshare.requests _ ≤ _
  generalize w.add (.step i r x (Sum.inr Reply.refused) []) = v at h
  refine ⟨le_trans (le_of_eq ?_) h.1, le_trans (le_of_eq (congrArg _ ?_)) h.2.1, le_trans (le_of_eq ?_) h.2.2⟩
  · unfold Reshare.blocks commandsOf
    induction v.events with
    | nil => rfl
    | cons e l ih =>
      rcases e with ⟨j, q, (c | y), o, n⟩ | j
      · rcases c with _ | _ | _ | _ | ((_ | _) | _) <;> simp [ih]
      · simpa using ih
      · simpa using ih
  · ext y
    simp only [Reshare.attempts, Set.mem_ofPred_eq, mem_commandsOf]
    exact ⟨fun ⟨j, q, a, I, h1, h2⟩ => ⟨a, I, ⟨j, q, h1⟩, h2⟩, fun ⟨a, I, ⟨j, q, h1⟩, h2⟩ => ⟨j, q, a, I, h1, h2⟩⟩
  · unfold Reshare.requests commandsOf
    induction v.events with
    | nil => rfl
    | cons e l ih =>
      rcases e with ⟨j, q, (c | y), o, n⟩ | j
      · cases c <;> exact congrArg (_ + ·) ih
      · exact (Nat.zero_add _).trans ih
      · exact (Nat.zero_add _).trans ih
end Deployment
end Refine.GraupelReshare
