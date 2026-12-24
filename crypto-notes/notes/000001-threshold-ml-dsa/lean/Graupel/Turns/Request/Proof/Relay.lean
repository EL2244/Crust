import Graupel.Turns.Request.Proof.Counts
/-! # The relay plays the form on request exactly -/
noncomputable section
namespace Graupel.OnRequest
namespace Rule
open Classical Function Common Common.Threshold
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO} {W : Rule S} {M : Model S}

/-! ## Logs that match -/
theorem sort_left {x' x} (h : W.sort x' = .inl x) : x' = x.map id .inl := by
  rcases x' with c | m | a <;> cases h <;> rfl
theorem sort_right {x' a} (h : W.sort x' = .inr a) : x' = .inr (.inr a) := by
  rcases x' with c | m | a <;> cases h
  rfl
theorem sort_map (x) : W.sort (x.map id .inl) = .inl x := by rcases x with c | m <;> rfl
variable (W) in
/-- The first list is the second with each message cut, and with answers from the store in between. -/
inductive Matches : List (Event W.scheme) → List (Event S) → Prop
  | nil : Matches [] []
  | corrupt {l' l} (i) : Matches l' l → Matches (.corrupt i :: l') (.corrupt i :: l)
  | step {l' l} (i run x y n) : Matches l' l →
      Matches (.step i run (Sum.map id .inl x) (W.sent y) n :: l') (.step i run x y n :: l)
  | ask {l' l} (i run a o) : Matches l' l → Matches (.step i run (.inr (.inr a)) o [] :: l') l
theorem matches_start (l : List τ.Id) : W.Matches (l.map .corrupt) (l.map .corrupt) := by
  induction l with
  | nil => exact .nil
  | cons i l ih => exact ih.corrupt i
variable {l' : List (Event W.scheme)} {l : List (Event S)}
theorem Matches.log (h : W.Matches l' l) (pub) : W.log ⟨pub, l'⟩ = W.cut ⟨pub, l⟩ := by
  refine congrArg (Log.mk pub) ?_
  induction h with
  | nil => rfl
  | corrupt i _ ih => exact congrArg (List.cons _) ih
  | step i run x y n _ ih => rcases x with c | m <;> exact congrArg (List.cons _) ih
  | ask i run a o _ ih => exact ih
theorem Matches.corrupt_iff (h : W.Matches l' l) (i) : .corrupt i ∈ l' ↔ .corrupt i ∈ l := by
  induction h with
  | nil => simp
  | corrupt j _ ih => simp [ih]
  | step j run x y n _ ih => simp [ih]
  | ask j run a o _ ih => simp [ih]
theorem Matches.step_iff (h : W.Matches l' l) (i run x o n) :
    .step i run (Sum.map id .inl x) o n ∈ l' ↔ ∃ y, o = W.sent y ∧ .step i run x y n ∈ l := by
  induction h with
  | nil => simp
  | corrupt j _ ih => simp [ih]
  | step j run' x' y' n' _ ih =>
    rw [List.mem_cons, ih]
    constructor
    · rintro (e | ⟨y, e, m⟩)
      · obtain ⟨rfl, rfl, e', rfl, rfl⟩ := Event.step.inj e
        obtain rfl : x = x' := Sum.inl.inj ((sort_map x).symm.trans ((congrArg W.sort e').trans (sort_map x')))
        exact ⟨y', rfl, .head _⟩
      · exact ⟨y, e, .tail _ m⟩
    · rintro ⟨y, rfl, m⟩
      rcases List.mem_cons.1 m with e | m
      · cases e; exact .inl rfl
      · exact .inr ⟨y, rfl, m⟩
  | ask j run' a o' _ ih =>
    rw [List.mem_cons, ih, or_iff_right]
    intro e
    rcases x with c | m <;> cases e
theorem Matches.ask_notes (h : W.Matches l' l) {i run a o n} (m : .step i run (.inr (.inr a)) o n ∈ l') : n = [] := by
  induction h with
  | nil => cases m
  | corrupt j _ ih => exact ih (by simpa using m)
  | step j run' x' y' n' _ ih =>
    refine ih ((List.mem_cons.1 m).resolve_left fun e => ?_)
    rcases x' with c | m <;> cases e
  | ask j run' a o' _ ih => exact (List.mem_cons.1 m).elim (fun e => (Event.step.inj e).2.2.2.2) ih

variable (W) in
/-- The state of the game on request, beside the relay's stores and the state of the whole game. -/
structure Tied (g' : Config W.scheme) (u : (τ.Id → Option W.Store) × Config S) : Prop where
  pub : g'.log.pub = u.2.log.pub
  events : W.Matches g'.log.events u.2.log.events
  state : ∀ i, (g'.state i).1 = u.2.state i
  shared : g'.shared = u.2.shared
  store : ∀ i, u.1 i = if u.2.log.Corrupt i then none else some (g'.state i).2
variable {g' : Config W.scheme} {k : τ.Id → Option W.Store} {g : Config S}
theorem Tied.log (h : W.Tied g' (k, g)) : W.log g'.log = W.cut g.log :=
  (h.events.log g'.log.pub).trans (congrArg (fun p => W.cut ⟨p, g.log.events⟩) h.pub)
theorem Tied.corrupt (h : W.Tied g' (k, g)) : g'.log.Corrupt = g.log.Corrupt :=
  funext fun i => propext (h.events.corrupt_iff i)
theorem Tied.started (h : W.Tied g' (k, g)) (i run t) : g'.log.Started i run t ↔ g.log.Started i run t :=
  ⟨fun ⟨o, n, m⟩ => let ⟨y, _, m⟩ := (h.events.step_iff i run (.inl t) o n).1 m; ⟨y, n, m⟩,
    fun ⟨y, n, m⟩ => ⟨_, n, (h.events.step_iff i run (.inl t) _ n).2 ⟨y, rfl, m⟩⟩⟩
theorem Tied.noted (h : W.Tied g' (k, g)) (i run y) : g'.log.Noted i run y ↔ g.log.Noted i run y := by
  refine ⟨fun ⟨x, o, n, m, u⟩ => ?_, fun ⟨x, o, n, m, u⟩ => ⟨_, _, n, (h.events.step_iff i run x _ n).2 ⟨o, rfl, m⟩, u⟩⟩
  cases e : W.sort x with
  | inl x =>
    obtain ⟨o, -, m⟩ := (h.events.step_iff i run x o n).1 (sort_left e ▸ m)
    exact ⟨x, o, n, m, u⟩
  | inr a =>
    obtain rfl := sort_right e
    rw [h.events.ask_notes m] at u; cases u
theorem Tied.goal (h : W.Tied g' (k, g)) {win : Goal S α} (b : W.Blind M win) (a) : W.goal win a g' = win a g := by
  rw [← b.goal a g, Rule.goal, h.log, funext h.state, h.shared]

/-! ## Moves -/
theorem link_eq (bad i) : W.scheme.link bad i = S.link bad i := by funext x z; cases x <;> rfl
theorem answer_whole (i run x) : (W.model M).answer (.step i run (Sum.map id .inl x)) g' =
    if ¬ g'.log.Corrupt i ∧ M.allows (W.log g'.log) i run x ∧ (x.isLeft → ∀ t, ¬ g'.log.Started i run t) then
      sample S.coins >>= fun u => (S.step i run x u (g'.state i).1).serve (S.link g'.log.Corrupt i) g'.shared >>= fun r =>
        pure (some (W.sent r.1.1.1, r.1.1.2), ⟨g'.log.add (.step i run (Sum.map id .inl x) (W.sent r.1.1.1) r.1.1.2),
          update g'.state i (r.1.2, W.keep run x r.1.1.1 (g'.state i).2), r.2⟩)
    else pure (none, g') := by
  rw [Model.answer]
  refine if_congr (and_congr_right fun _ => and_congr ?_ ?_) ?_ rfl
  · simp only [model, sort_map, Sum.getLeft?_inl, Option.mem_def, Option.some.injEq, forall_eq']
  · cases x <;> rfl
  · refine congrArg (sample S.coins >>= ·) (funext fun u => ?_)
    have e : W.scheme.step i run (Sum.map id .inl x) u (g'.state i) = (fun y => ((W.sent y.1.1, y.1.2), y.2,
        W.keep run x y.1.1 (g'.state i).2)) <$> S.step i run x u (g'.state i).1 := by cases x <;> rfl
    rw [e, link_eq]
    exact (congrArg (· >>= _) (serve_map ..)).trans (bind_map_left ..)
theorem answer_ask (i run a) (ok : ¬ g'.log.Corrupt i) : ((W.model M).answer (.step i run (.inr (.inr a))) g').Same
    (pure (some ((W.serve a (g'.state i).2).1, []), ⟨g'.log.add (.step i run (.inr (.inr a)) (W.serve a (g'.state i).2).1 []),
      update g'.state i ((g'.state i).1, (W.serve a (g'.state i).2).2), g'.shared⟩)) := by
  rw [Model.answer, if_pos ⟨ok, nofun, nofun⟩]
  exact Prog.Same.sample_const _ _
theorem corrupt_add {w : Log S} {i j run x o n} : (w.add (.step j run x o n)).Corrupt i ↔ w.Corrupt i := by
  simp [Log.Corrupt, Log.add]
theorem Tied.after (h : W.Tied g' (k, g)) {i} (ok : ¬ g.log.Corrupt i) {l' l} (m : W.Matches l' l)
    (c : ∀ j, .corrupt j ∈ l ↔ g.log.Corrupt j) (s s' z) :
    W.Tied ⟨⟨g'.log.pub, l'⟩, update g'.state i (s, s'), z⟩ (update k i (some s'), ⟨⟨g.log.pub, l⟩, update g.state i s, z⟩) := by
  refine ⟨h.pub, m, fun j => ?_, rfl, fun j => ?_⟩ <;> by_cases e : j = i
  · subst e; simp
  · simpa [update_of_ne e] using h.state j
  · subst e
    refine Eq.trans ?_ (if_neg fun u => ok ((c j).1 u)).symm
    simp
  · simp only [update_of_ne e]
    exact (h.store j).trans (if_congr (c j).symm rfl rfl)
variable (W) in
/-- The relay's answers. -/
def host (x : Move W.scheme) (k : τ.Id → Option W.Store) : Prog (Move S) Move.Reply (x.Reply × (τ.Id → Option W.Store)) :=
  (W.relay (α := Unit)).host x k
theorem host_bad {i} (e : k i = none) (run x) : W.host (.step i run x) k = pure (none, k) := by
  simp only [host, relay, e]; rfl
theorem host_bad' {i} (e : k i = none) : W.host (.corrupt i) k = pure (none, k) := by simp only [host, relay, e]; rfl
theorem host_whole {i s} (e : k i = some s) (run x) : W.host (.step i run (Sum.map id .inl x)) k =
    (fun y => (y.map fun y => (W.sent y.1, y.2), update k i (some (y.elim s fun y => W.keep run x y.1 s)))) <$>
      call (Move.step i run x) := by simp only [host, relay, e, sort_map]; rfl
theorem host_ask {i s} (e : k i = some s) (run a) : W.host (.step i run (.inr (.inr a))) k =
    pure (some ((W.serve a s).1, []), update k i (some (W.serve a s).2)) := by simp only [host, relay, e]; rfl
theorem host_corrupt {i s} (e : k i = some s) : W.host (.corrupt i) k =
    (fun y => (y.map (·, s), if y.isSome then update k i none else k)) <$> call (Move.corrupt i) := by
  simp only [host, relay, e]; rfl
theorem host_ideal (c x) : W.host (.ideal c x) k = (·, k) <$> call (Move.ideal (S := S) c x) := rfl
variable (W M) in
/-- The relay over the whole game, as one host. -/
def joined (x : Move W.scheme) (u : (τ.Id → Option W.Store) × Config S) :
    Prog O RO (x.Reply × (τ.Id → Option W.Store) × Config S) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (W.host x u.1).serve M.answer u.2
theorem inStep (allows : ∀ w, M.allows (W.cut w) = M.allows w) (corruptible : ∀ w, M.corruptible (W.cut w) = M.corruptible w) :
    InStep (W.model M).answer (W.joined M) β W.Tied := by
  rintro x g' ⟨k, g⟩ κ κ' h u
  unfold joined
  dsimp only
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact .right (call z) fun r => u r _ _ h
  · by_cases bad : g.log.Corrupt i
    · rw [Model.answer, if_neg fun c => c.1 (h.corrupt ▸ bad), host_bad ((h.store i).trans (if_pos bad))]
      exact u none _ _ h
    have e : k i = some (g'.state i).2 := (h.store i).trans (if_neg bad)
    cases e' : W.sort x with
    | inl x =>
      obtain rfl := sort_left e'
      rw [answer_whole, h.log, allows, h.corrupt, host_whole e, serve_map, serve_call, bind_map_left, bind_map_left,
        Model.answer]
      simp only [h.started]
      by_cases c : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)
      · simp only [if_pos c, LawfulMonad.bind_assoc, h.state, h.shared]
        refine .right _ fun v => .right _ fun r => u _ _ _ ?_
        exact h.after bad (h.events.step ..) (fun _ => corrupt_add) ..
      · rw [if_neg c, if_neg c]
        refine u none _ _ ?_
        simpa [← e] using h
    | inr a =>
      obtain rfl := sort_right e'
      refine ((answer_ask i run a (h.corrupt ▸ bad)).left κ).trans ?_
      rw [host_ask e]
      refine u _ _ _ ?_
      have := h.after bad (h.events.ask i run a (W.serve a (g'.state i).2).1) (fun _ => Iff.rfl) (g.state i)
        (W.serve a (g'.state i).2).2 g.shared
      rw [update_eq_self] at this
      rw [h.state, h.shared]
      exact this
  · have ec : (W.model M).corruptible g'.log i = M.corruptible g.log i := by
      show M.corruptible (W.log _) i = _; rw [h.log, corruptible]
    by_cases bad : g.log.Corrupt i
    · rw [Model.answer, if_neg fun c => c.2 (h.corrupt ▸ bad), host_bad' ((h.store i).trans (if_pos bad))]
      exact u none _ _ h
    have e : k i = some (g'.state i).2 := (h.store i).trans (if_neg bad)
    rw [host_corrupt e, serve_map, serve_call, bind_map_left, bind_map_left, Model.answer, Model.answer, ec, h.corrupt]
    split_ifs with c
    · refine Prog.Same.trans (.of_eq ?_) (u (some (g.state i, (g'.state i).2)) { g' with log := g'.log.add (.corrupt i) }
        (update k i none, { g with log := g.log.add (.corrupt i) }) ⟨h.pub, h.events.corrupt i, h.state, h.shared, fun j => ?_⟩)
      · exact congrArg (fun s => κ (some (s, (g'.state i).2), _)) (h.state i)
      · by_cases e : j = i
        · subst e; simp [Log.Corrupt, Log.add]
        · simp only [update_of_ne e]
          exact (h.store j).trans (if_congr (by simp [Log.Corrupt, Log.add, e]) rfl rfl)
    · exact u none _ _ h
  · rw [host_ideal, serve_map, serve_call, bind_map_left, bind_map_left, Model.answer, Model.answer, h.corrupt]
    split_ifs with c
    · rw [bind_map_left, bind_map_left, h.shared]
      exact .right _ fun r => u _ _ _ ⟨h.pub, h.events, h.state, rfl, h.store⟩
    · exact u none _ _ h

/-! ## The whole run -/
/-- A goal on the new game that agrees with win on tied states has the chance of the relay. -/
theorem relayed (allows : ∀ w, M.allows (W.cut w) = M.allows w) (corruptible : ∀ w, M.corruptible (W.cut w) = M.corruptible w)
    {win' : Goal W.scheme α} {win : Goal S α} (e : ∀ a g' k g, W.Tied g' (k, g) → win' a g' = win a g) (E C A) :
    (W.model M).adv E C win' A = M.adv E C win (W.relay.run A) := by
  refine Prog.Same.pr ?_ E
  unfold Model.game Model.play
  simp only [LawfulMonad.bind_assoc, bind_map_left]
  refine .right _ fun d => ?_
  have run : W.relay.run A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none) = Prod.fst <$>
      (A (d.1, fun i => if i ∈ C then some (d.2.1 i, W.empty) else none)).serve W.host
        fun i => if i ∈ C then none else some W.empty := by
    refine congrArg₂ (fun x y => Prod.fst <$> (A (d.1, x)).serve W.host y) (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases m : i ∈ C <;> simp [m]
  rw [run, serve_map, serve_serve_pair, bind_map_left, bind_map_left]
  refine (inStep allows corruptible).serve _ ⟨rfl, matches_start _, fun _ => rfl, rfl, fun i => ?_⟩
    fun a g' ⟨k, g⟩ h => .of_eq (e a g' k g h)
  exact if_congr (by simp [Log.Corrupt]) rfl rfl
/-- Each play on request ends in a state that is tied to a state of the whole game. -/
theorem tied_play (C) (A : Adversary W.scheme α) : Leaves (fun r => ∃ u, W.Tied r.2 u) ((W.model M).play C A) := by
  have one (x) (g : Config W.scheme) (l) (h : W.Matches g.log.events l) :
      Leaves (fun r => ∃ l, W.Matches r.2.log.events l) ((W.model M).answer x g) := by
    rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
    · exact fun _ => ⟨l, h⟩
    · cases e : W.sort x with
      | inl x =>
        rw [sort_left e, answer_whole]
        split_ifs
        exacts [Hop.leaves_bind (Hop.leaves_true _) fun _ _ => Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ⟨_, h.step ..⟩,
          ⟨l, h⟩]
      | inr a =>
        rw [sort_right e, Model.answer]
        split_ifs
        exacts [fun _ => ⟨l, h.ask ..⟩, ⟨l, h⟩]
    · rw [Model.answer]
      split_ifs
      exacts [⟨_, h.corrupt i⟩, ⟨l, h⟩]
    · rw [Model.answer]
      split_ifs
      exacts [Hop.leaves_map _ fun _ => ⟨l, h⟩, ⟨l, h⟩]
  have all (p : Prog (Move W.scheme) Move.Reply α) (g : Config W.scheme) (l) (h : W.Matches g.log.events l) :
      Leaves (fun r => ∃ l, W.Matches r.2.log.events l) (p.serve (W.model M).answer g) := by
    induction p generalizing g l with
    | ret a => exact ⟨l, h⟩
    | draw q k ih => exact fun b => ih b g l h
    | ask x k ih => exact Hop.leaves_bind (one x g l h) fun r ⟨l, u⟩ => ih r.1 r.2 l u
  refine Hop.leaves_bind (Hop.leaves_true _) fun d _ => ?_
  dsimp only
  rw [← bind_pure (Prog.serve ..)]
  exact Hop.leaves_bind (all _ _ _ (matches_start _)) fun r ⟨l, u⟩ =>
    ⟨(fun i => if (⟨r.2.log.pub, l⟩ : Log S).Corrupt i then none else some (r.2.state i).2,
      ⟨⟨r.2.log.pub, l⟩, fun i => (r.2.state i).1, r.2.shared⟩), rfl, u, fun _ => rfl, rfl, fun _ => rfl⟩
theorem passes : Passes (W.relay (α := α)) := by
  refine ⟨fun _ => ⟨_, rfl⟩, rfl, fun _ _ => rfl, fun x k hx => ?_⟩
  show Law.Calls _ (W.host x k) 0
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · cases hx
  · cases e : k i
    · rw [host_bad e]; trivial
    · cases e' : W.sort x
      · rw [sort_left e', host_whole e]; exact ⟨le_rfl, fun _ => trivial⟩
      · rw [sort_right e', host_ask e]; trivial
  · cases e : k i
    · rw [host_bad' e]; trivial
    · rw [host_corrupt e]; exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem few (x) (k) (hx : x.isOracle = false) : Law.Calls (!Move.isOracle ·) ((W.relay (α := α)).host x k) 1 := by
  show Law.Calls _ (W.host x k) 1
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · cases hx
  · cases e : k i
    · rw [host_bad e]; trivial
    · cases e' : W.sort x
      · rw [sort_left e', host_whole e]; exact ⟨le_rfl, fun _ => trivial⟩
      · rw [sort_right e', host_ask e]; trivial
  · cases e : k i
    · rw [host_bad' e]; trivial
    · rw [host_corrupt e]; exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
theorem absorbs : W.Absorbs α := fun A n u y => by
  obtain ⟨v, -, e⟩ := (passes (W := W) (α := α)).run y
  rw [e]
  refine Law.calls_map.2 (one_mul n ▸ calls_serve (k := 1) (fun x k => ?_) (u _) _)
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · cases e' : W.sort x
    · rw [sort_left e', isMessage, sort_map]; exact few _ k rfl
    · show Law.Calls _ (W.host (.step i run x) k) _
      cases e : k i
      · rw [host_bad e]; trivial
      · rw [sort_right e', host_ask e]; trivial
  · exact few _ k rfl
  · exact few _ k rfl
end Rule
theorem relays_hold : Relays := fun _ _ _ _ _ _ =>
  ⟨fun _ _ E C A b => Rule.relayed b.allows b.corruptible (fun a _ _ _ h => h.goal b a) E C A,
    Rule.passes.counts Rule.few, Rule.passes.lifts, Rule.absorbs⟩
end Graupel.OnRequest
