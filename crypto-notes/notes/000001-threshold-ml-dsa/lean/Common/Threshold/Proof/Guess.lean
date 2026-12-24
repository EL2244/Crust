import Common.Threshold.Statement.Guess
import Common.Threshold.Proof.Simulate
import Common.Tools.Law
/-! # Proof of the guessing theorems: the reduction plays the game that it claims

The reduction keeps the states of the machines of `G`, runs them itself and passes every other move on. While the
adversary corrupts no machine outside `G`, its view under the reduction is its view in the original game, step by
step: each answer of the one is a part of a joint program whose other part is the answer of the other. The logs then
differ only by the events of the machines of `G`. -/
noncomputable section
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-! ## Steps on the oracles alone -/
/-- The calls of a step, when no ideal resource exists, go to the oracles. -/
def viaOracle [IsEmpty S.Ask] : (x : O ⊕ S.Ask) → Prog O RO (Two RO S.Ans x)
  | .inl o => call o | .inr a => isEmptyElim a
theorem serve_link [IsEmpty S.Ask] {β : Type} (bad : τ.Id → Prop) (i : τ.Id) (q : Prog (O ⊕ S.Ask) (Two RO S.Ans) β)
    (z : S.Shared) : q.serve (S.link bad i) z = (fun a => (a, z)) <$> q.via viaOracle := by
  induction q with
  | ret a => rfl
  | draw d f ih => simp only [Prog.serve, Prog.via, ih]; rfl
  | ask x f ih =>
    obtain ⟨o, rfl⟩ : ∃ o, x = .inl o := by
      rcases x with o | a
      · exact ⟨o, rfl⟩
      · exact (IsEmpty.false a).elim
    show ((call o).bind (fun a => Prog.ret (a, z))).bind (fun r => (f r.1).serve (S.link bad i) r.2) =
      (fun a => (a, z)) <$> ((call o).bind fun r => (f r).via viaOracle)
    rw [Prog.map_bind', Prog.bind_assoc]
    exact congrArg _ (funext fun a => ih a)
theorem serve_moves [IsEmpty S.Ask] {β : Type} (M : Model S)
    (v : (x : O ⊕ S.Ask) → Prog (Move S) Move.Reply (Two RO S.Ans x))
    (hv : ∀ o, v (.inl o) = call (R := Move.Reply) (Move.oracle o)) (q : Prog (O ⊕ S.Ask) (Two RO S.Ans) β)
    (g : Config S) : (q.via v).serve M.answer g = (fun a => (a, g)) <$> q.via viaOracle := by
  induction q with
  | ret a => rfl
  | draw d f ih => simp only [Prog.serve, Prog.via, ih]; rfl
  | ask x f ih =>
    obtain ⟨o, rfl⟩ : ∃ o, x = .inl o := by
      rcases x with o | a
      · exact ⟨o, rfl⟩
      · exact (IsEmpty.false a).elim
    show ((v (.inl o)).bind _).serve M.answer g = _
    rw [hv, Prog.serve_bind]
    show ((call o).bind (fun a => Prog.ret (a, g))).bind _ = (fun a => (a, g)) <$> ((call o).bind fun r => (f r).via viaOracle)
    rw [Prog.map_bind', Prog.bind_assoc]
    exact congrArg _ (funext fun a => ih a)

/-! ## The log only grows -/
def Event.who : Event S → τ.Id | .step i .. => i | .corrupt i => i
theorem answer_grows (M : Model S) (x : Move S) (g : Config S) :
    Leaves (fun r => r.2.log.pub = g.log.pub ∧ ∀ e ∈ g.log.events, e ∈ r.2.log.events) (M.answer x g) := by
  cases x with
  | oracle o => exact fun _ => ⟨rfl, fun _ h => h⟩
  | step i run x =>
    simp only [Model.answer]
    split_ifs
    · refine Leaves.bind (P := fun _ => True) ?_ fun c _ => Leaves.bind (P := fun _ => True) ?_ fun r _ => ?_
      · exact fun _ => trivial
      · exact Leaves.of_forall (fun _ => trivial) _
      · exact ⟨rfl, fun e h => List.mem_cons_of_mem _ h⟩
    · exact ⟨rfl, fun _ h => h⟩
  | corrupt i => simp only [Model.answer]; split_ifs <;> exact ⟨rfl, fun e h => by first | exact h | exact List.mem_cons_of_mem _ h⟩
  | ideal c x =>
    simp only [Model.answer]; split_ifs
    · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨rfl, fun _ h => h⟩) _)
    · exact ⟨rfl, fun _ h => h⟩
end Common.Threshold

/-! ## The relation between the two games -/
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- How the reduction's state follows the original game, while no machine outside `G` is corrupt. The reduction holds
the machines of `G` less `C`, the machines of `C` are corrupt in both games, and the reduction's log is the original one
less the events of the machines of `G`, with all of `G` corrupt from the start. -/
structure Tracks (C G : Finset τ.Id) (ga : Config S) (k : Kept S) (gs : Config S) : Prop where
  pub : gs.log.pub = ga.log.pub
  shared : gs.shared = ga.shared
  out : ∀ i ∉ G, gs.state i = ga.state i
  held : ∀ i ∈ G, i ∉ C → k.state i = some (ga.state i)
  lost : ∀ i ∈ C, k.state i = none ∧ ga.log.Corrupt i
  gone : ∀ i ∈ G, i ∉ C → (i ∈ k.gone ↔ ga.log.Corrupt i)
  started : ∀ i ∈ G, ∀ run, (i, run) ∈ k.started ↔ ∃ t, ga.log.Started i run t
  events : ∀ e, e ∈ gs.log.events ↔ (e ∈ ga.log.events ∧ e.who ∉ G) ∨ ∃ i ∈ G, e = .corrupt i
/-- The adversary has corrupted a machine outside `G`. -/
def Diverged (G : Finset τ.Id) (ga : Config S) : Prop := ∃ i ∉ G, ga.log.Corrupt i
/-- The reduction and the static game below it, as one host. -/
def Model.joint [IsEmpty S.Ask] (Ms : Model S) (b : Bool) (ok : Command τ ⊕ S.In → Prop) (G : Finset τ.Id) (x : Move S)
    (s : Kept S × Config S) : Prog O RO (x.Reply × Kept S × Config S) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (guessHost b ok G x s.1).serve Ms.answer s.2

theorem Tracks.corrupt_s {C G : Finset τ.Id} {ga gs : Config S} {k : Kept S} (ht : Tracks C G ga k gs)
    (hd : ¬ Diverged G ga) (i : τ.Id) : gs.log.Corrupt i ↔ i ∈ G := by
  unfold Log.Corrupt; rw [ht.events]
  constructor
  · rintro (⟨h, hw⟩ | ⟨j, hj, e⟩)
    · exact absurd ⟨i, hw, h⟩ hd
    · cases e; exact hj
  · exact fun h => .inr ⟨i, h, rfl⟩
theorem Tracks.corrupt_a {G : Finset τ.Id} {ga : Config S} (hd : ¬ Diverged G ga) {i : τ.Id} (h : ga.log.Corrupt i) :
    i ∈ G := by by_contra hi; exact hd ⟨i, hi, h⟩
theorem Tracks.step_s {C G : Finset τ.Id} {ga gs : Config S} {k : Kept S} (ht : Tracks C G ga k gs) (i : τ.Id) (run : ℕ)
    (x : Command τ ⊕ S.In) (o : S.Out) (n : List (Note τ)) :
    Event.step i run x o n ∈ gs.log.events ↔ i ∉ G ∧ Event.step i run x o n ∈ ga.log.events := by
  rw [ht.events]; constructor
  · rintro (⟨h, hw⟩ | ⟨j, -, e⟩)
    · exact ⟨hw, h⟩
    · cases e
  · exact fun ⟨hw, h⟩ => .inl ⟨h, hw⟩
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The relation that a joint answer must keep. -/
def Keeps (C G : Finset τ.Id) {ρ : Type} (r : (ρ × Config S) × (ρ × Kept S × Config S)) : Prop :=
  (r.1.1 = r.2.1 ∧ Tracks C G r.1.2 r.2.2.1 r.2.2.2) ∨ Diverged G r.1.2

theorem agree_oracle [IsEmpty S.Ask] (Ma Ms : Model S) (b : Bool) (ok : Command τ ⊕ S.In → Prop) (C G : Finset τ.Id) (o : O) (ga : Config S)
    (k : Kept S) (gs : Config S) (ht : Tracks C G ga k gs) :
    ∃ P : Prog O RO ((RO o × Config S) × (RO o × Kept S × Config S)),
      Ma.answer (.oracle o) ga = Prod.fst <$> P ∧ Ms.joint b ok G (.oracle o) (k, gs) = Prod.snd <$> P ∧
      Leaves (Keeps C G) P :=
  ⟨(fun r => ((r, ga), (r, k, gs))) <$> call o, rfl, rfl, fun _ => .inl ⟨rfl, ht⟩⟩

theorem agree_corrupt [IsEmpty S.Ask] (Ma Ms : Model S) (b : Bool) (ok : Command τ ⊕ S.In → Prop) (C G : Finset τ.Id)
    (hca : ∀ w i, Ma.corruptible w i ↔ b = true) (hbC : b = true → C = ∅) (i : τ.Id) (ga : Config S)
    (k : Kept S) (gs : Config S) (ht : Tracks C G ga k gs) :
    ∃ P : Prog O RO ((Option S.State × Config S) × (Option S.State × Kept S × Config S)),
      Ma.answer (.corrupt i) ga = Prod.fst <$> P ∧ Ms.joint b ok G (.corrupt i) (k, gs) = Prod.snd <$> P ∧
      Leaves (Keeps C G) P := by
  refine ⟨.ret ((if Ma.corruptible ga.log i ∧ ¬ ga.log.Corrupt i then
      (some (ga.state i), { ga with log := ga.log.add (.corrupt i) }) else (none, ga)),
    ((if b = true ∧ i ∈ G ∧ i ∉ k.gone then (k.state i, (⟨k.state, i :: k.gone, k.started⟩ : Kept S)) else (none, k)).1,
      (if b = true ∧ i ∈ G ∧ i ∉ k.gone then (k.state i, (⟨k.state, i :: k.gone, k.started⟩ : Kept S)) else (none, k)).2,
      gs)), rfl, ?_, ?_⟩
  · simp only [Model.joint, guessHost]; rfl
  · show Keeps C G _
    by_cases hb : b = true
    · have hC := hbC hb
      have hc : Ma.corruptible ga.log i := (hca _ _).2 hb
      simp only [hc, hb, true_and]
      by_cases hi : i ∈ G
      · have hiC : i ∉ C := by simp [hC]
        have hgi := ht.gone i hi hiC
        by_cases hci : ga.log.Corrupt i
        · simp only [hci, not_true_eq_false, if_false, hi, hgi.2 hci, true_and]
          exact .inl ⟨rfl, ht⟩
        have hgn : i ∉ k.gone := fun h => hci (hgi.1 h)
        simp only [hci, not_false_eq_true, if_true, hi, hgn, true_and]
        have hk := ht.held i hi hiC
        refine .inl ⟨hk.symm, ?_⟩
        refine ⟨ht.pub, ht.shared, ht.out, ht.held, fun j hj => by simp [hC] at hj, fun j hj hjC => ?_, ?_, ?_⟩
        · simp only [Log.Corrupt, Log.add, List.mem_cons, Event.corrupt.injEq]
          have := ht.gone j hj hjC; simp only [Log.Corrupt] at this; rw [this]
        · intro j hj run; rw [ht.started j hj run]
          simp only [Log.Started, Log.add, List.mem_cons, reduceCtorEq, false_or]
        · intro e; rw [ht.events e]
          simp only [Log.add, List.mem_cons]
          constructor
          · rintro (⟨h, hw⟩ | h)
            · exact .inl ⟨.inr h, hw⟩
            · exact .inr h
          · rintro (⟨h | h, hw⟩ | h)
            · subst h; exact .inr ⟨i, hi, rfl⟩
            · exact .inl ⟨h, hw⟩
            · exact .inr h
      · simp only [hi, false_and, if_false]
        by_cases hci : ga.log.Corrupt i
        · simp only [hci, not_true_eq_false, if_false]; exact .inl ⟨rfl, ht⟩
        · simp only [hci, not_false_eq_true, if_true]
          exact .inr ⟨i, hi, by simp [Log.Corrupt, Log.add]⟩
    · have hc : ¬ Ma.corruptible ga.log i := fun h => hb ((hca _ _).1 h)
      simp only [hc, false_and, if_false, hb]
      exact .inl ⟨rfl, ht⟩
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- A run of one step on the oracles. -/
def runOn [IsEmpty S.Ask] (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (c : S.Coins) (s : S.State) :
    Prog O RO ((S.Out × List (Note τ)) × S.State) := (S.step i run x c s).via viaOracle
/-- The configuration after a step. -/
def Config.after (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (a : (S.Out × List (Note τ)) × S.State) :
    Config S := ⟨g.log.add (.step i run x a.1.1 a.1.2), update g.state i a.2, g.shared⟩

theorem answer_step_run [IsEmpty S.Ask] (M : Model S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (g : Config S)
    (hc : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) :
    M.answer (.step i run x) g = (sample S.coins).bind fun c =>
      (runOn i run x c (g.state i)).bind fun a => .ret (some a.1, g.after i run x a) := by
  simp only [Model.answer, if_pos hc, Prog.bind_eq, serve_link, Prog.bind_map', runOn]; rfl
theorem answer_step_stop (M : Model S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (g : Config S)
    (hc : ¬ (¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t))) :
    M.answer (.step i run x) g = .ret (none, g) := by
  simp only [Model.answer, if_neg hc]; rfl
/-- What the reduction keeps after a step of a machine that it runs. -/
def Kept.after (k : Kept S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (a : (S.Out × List (Note τ)) × S.State) :
    Kept S := ⟨update k.state i (some a.2), k.gone, if x.isLeft then (i, run) :: k.started else k.started⟩
variable [IsEmpty S.Ask] (Ms : Model S) (b : Bool) (ok : Command τ ⊕ S.In → Prop) (G : Finset τ.Id) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In)
  (k : Kept S) (gs : Config S)
theorem joint_step_out (hi : i ∉ G) :
    Ms.joint b ok G (.step i run x) (k, gs) = (fun r => (r.1, k, r.2)) <$> Ms.answer (.step i run x) gs := by
  simp only [Model.joint, guessHost, if_neg hi, serve_map, serve_call]
  simp only [Prog.map_eq, Prog.bind_assoc]; rfl
theorem joint_step_gone (hi : i ∈ G) (hg : i ∈ k.gone ∨ ¬ ok x) :
    Ms.joint b ok G (.step i run x) (k, gs) = .ret (none, k, gs) := by
  simp only [Model.joint, guessHost, if_pos hi, if_pos hg]; rfl
theorem joint_step_lost (hi : i ∈ G) (hg : ¬ (i ∈ k.gone ∨ ¬ ok x)) (hs : k.state i = none) :
    Ms.joint b ok G (.step i run x) (k, gs) = .ret (none, k, gs) := by
  simp only [Model.joint, guessHost, if_pos hi, if_neg hg, hs]; rfl
theorem joint_step_again (hi : i ∈ G) (hg : ¬ (i ∈ k.gone ∨ ¬ ok x)) {s : S.State} (hs : k.state i = some s)
    (ha : x.isLeft ∧ (i, run) ∈ k.started) : Ms.joint b ok G (.step i run x) (k, gs) = .ret (none, k, gs) := by
  simp only [Model.joint, guessHost, if_pos hi, if_neg hg, hs, if_pos ha]; rfl
theorem joint_step_run (hi : i ∈ G) (hg : ¬ (i ∈ k.gone ∨ ¬ ok x)) {s : S.State} (hs : k.state i = some s)
    (ha : ¬ (x.isLeft ∧ (i, run) ∈ k.started)) : Ms.joint b ok G (.step i run x) (k, gs) = (sample S.coins).bind fun c =>
      (runOn i run x c s).bind fun a => .ret (some a.1, k.after i run x a, gs) := by
  simp only [Model.joint, guessHost, if_pos hi, if_neg hg, hs, if_neg ha, Scheme.stepHere, Prog.bind_eq,
    Prog.serve_bind, Prog.bind_assoc, Prog.map_bind']
  show Prog.draw S.coins _ = Prog.draw S.coins _
  refine congrArg _ (funext fun c => ?_)
  show ((S.step i run x c s).via _).serve Ms.answer gs >>= _ = _
  rw [serve_moves Ms _ (fun _ => rfl), Prog.bind_eq, Prog.bind_map']
  rfl
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

theorem Config.corrupt_after (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In)
    (a : (S.Out × List (Note τ)) × S.State) (j : τ.Id) : (g.after i run x a).log.Corrupt j ↔ g.log.Corrupt j := by
  simp [Config.after, Log.Corrupt, Log.add]
theorem Config.started_after (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In)
    (a : (S.Out × List (Note τ)) × S.State) (j : τ.Id) (run' : ℕ) (t : Command τ) :
    (g.after i run x a).log.Started j run' t ↔ (j = i ∧ run' = run ∧ x = .inl t) ∨ g.log.Started j run' t := by
  simp only [Config.after, Log.Started, Log.add, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨o, n, ⟨rfl, rfl, rfl, -, -⟩ | h⟩
    · exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨o, n, h⟩
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨o, n, h⟩)
    · exact ⟨_, _, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨o, n, .inr h⟩
variable {C G : Finset τ.Id} {ga gs : Config S} {k : Kept S}
theorem Tracks.started_s (ht : Tracks C G ga k gs) (i : τ.Id) (run : ℕ) (t : Command τ) :
    gs.log.Started i run t ↔ i ∉ G ∧ ga.log.Started i run t := by
  simp only [Log.Started, ht.step_s]
  exact ⟨fun ⟨o, n, hi, h⟩ => ⟨hi, o, n, h⟩, fun ⟨hi, o, n, h⟩ => ⟨o, n, hi, h⟩⟩
theorem Tracks.noted_s (ht : Tracks C G ga k gs) (i : τ.Id) (run : ℕ) (y : Note τ) :
    gs.log.Noted i run y ↔ i ∉ G ∧ ga.log.Noted i run y := by
  simp only [Log.Noted, ht.step_s]
  exact ⟨fun ⟨x, o, n, ⟨hi, h⟩, hy⟩ => ⟨hi, x, o, n, h, hy⟩, fun ⟨hi, x, o, n, h, hy⟩ => ⟨x, o, n, ⟨hi, h⟩, hy⟩⟩
/-- A step of a machine that the reduction passes on. -/
theorem Tracks.after_out (ht : Tracks C G ga k gs) {i : τ.Id} (hi : i ∉ G) (run : ℕ) (x : Command τ ⊕ S.In)
    (a : (S.Out × List (Note τ)) × S.State) : Tracks C G (ga.after i run x a) k (gs.after i run x a) := by
  refine ⟨ht.pub, ht.shared, fun j hj => ?_, fun j hj hjC => ?_, fun j hj => ?_, fun j hj hjC => ?_, fun j hj run' => ?_,
    fun e => ?_⟩
  · by_cases e : j = i
    · subst e; simp [Config.after]
    · simp [Config.after, e, ht.out j hj]
  · have e : j ≠ i := fun e => hi (e ▸ hj)
    simp [Config.after, e, ht.held j hj hjC]
  · exact ⟨(ht.lost j hj).1, (Config.corrupt_after ..).2 (ht.lost j hj).2⟩
  · rw [Config.corrupt_after]; exact ht.gone j hj hjC
  · have e : j ≠ i := fun e => hi (e ▸ hj)
    simp only [Config.started_after, e, false_and, false_or]; exact ht.started j hj run'
  · simp only [Config.after, Log.add, List.mem_cons, ht.events e]
    constructor
    · rintro (rfl | ⟨h, hw⟩ | h)
      · exact .inl ⟨.inl rfl, hi⟩
      · exact .inl ⟨.inr h, hw⟩
      · exact .inr h
    · rintro (⟨rfl | h, hw⟩ | h)
      · exact .inl rfl
      · exact .inr (.inl ⟨h, hw⟩)
      · exact .inr (.inr h)
/-- A step of a machine that the reduction runs. -/
theorem Tracks.after_in (ht : Tracks C G ga k gs) {i : τ.Id} (hi : i ∈ G) (hiC : i ∉ C) (run : ℕ)
    (x : Command τ ⊕ S.In) (a : (S.Out × List (Note τ)) × S.State) :
    Tracks C G (ga.after i run x a) (k.after i run x a) gs := by
  refine ⟨ht.pub, ht.shared, fun j hj => ?_, fun j hj hjC => ?_, fun j hj => ?_, fun j hj hjC => ?_, fun j hj run' => ?_,
    fun e => ?_⟩
  · have e : j ≠ i := fun e => hj (e ▸ hi)
    simp [Config.after, e, ht.out j hj]
  · by_cases e : j = i
    · subst e; simp [Config.after, Kept.after]
    · simp [Config.after, Kept.after, e, ht.held j hj hjC]
  · have e : j ≠ i := fun e => hiC (e ▸ hj)
    exact ⟨by simp [Kept.after, e, (ht.lost j hj).1], (Config.corrupt_after ..).2 (ht.lost j hj).2⟩
  · rw [Config.corrupt_after]; exact ht.gone j hj hjC
  · simp only [Config.started_after, exists_or, ← ht.started j hj run']
    rcases x with t | y
    · simp [Kept.after]
    · simp [Kept.after]
  · simp only [Config.after, Log.add, List.mem_cons, ht.events e]
    constructor
    · rintro (⟨h, hw⟩ | h)
      · exact .inl ⟨.inr h, hw⟩
      · exact .inr h
    · rintro (⟨rfl | h, hw⟩ | h)
      · exact absurd hi hw
      · exact .inl ⟨h, hw⟩
      · exact .inr h

theorem agree_step [IsEmpty S.Ask] (Ma Ms : Model S) (b : Bool) (ok : Command τ ⊕ S.In → Prop)
    (hMa : ∀ w i run x, Ma.allows w i run x ↔ ok x) (hMs : ∀ w i run x, Ms.allows w i run x ↔ ok x) (i : τ.Id) (run : ℕ)
    (x : Command τ ⊕ S.In)
    (ht : Tracks C G ga k gs) (hd : ¬ Diverged G ga) :
    ∃ P : Prog O RO ((Option (S.Out × List (Note τ)) × Config S) × (Option (S.Out × List (Note τ)) × Kept S × Config S)),
      Ma.answer (.step i run x) ga = Prod.fst <$> P ∧ Ms.joint b ok G (.step i run x) (k, gs) = Prod.snd <$> P ∧
      Leaves (Keeps C G) P := by
  have stop (ha : Ma.answer (.step i run x) ga = .ret (none, ga))
      (hs : Ms.joint b ok G (.step i run x) (k, gs) = .ret (none, k, gs)) :
      ∃ P : Prog O RO ((Option (S.Out × List (Note τ)) × Config S) × (Option (S.Out × List (Note τ)) × Kept S × Config S)),
      Ma.answer (.step i run x) ga = Prod.fst <$> P ∧ Ms.joint b ok G (.step i run x) (k, gs) = Prod.snd <$> P ∧
      Leaves (Keeps C G) P := ⟨.ret ((none, ga), (none, k, gs)), ha, hs, .inl ⟨rfl, ht⟩⟩
  by_cases hi : i ∈ G
  · by_cases hiC : i ∈ C
    · refine stop (answer_step_stop _ _ _ _ _ fun h => h.1 (ht.lost i hiC).2) ?_
      by_cases hg : i ∈ k.gone ∨ ¬ ok x
      · exact joint_step_gone Ms b ok G i run x k gs hi hg
      · exact joint_step_lost Ms b ok G i run x k gs hi hg (ht.lost i hiC).1
    by_cases hg : i ∈ k.gone ∨ ¬ ok x
    · refine stop (answer_step_stop _ _ _ _ _ fun h => ?_) (joint_step_gone Ms b ok G i run x k gs hi hg)
      rcases hg with hg | hg
      · exact h.1 ((ht.gone i hi hiC).1 hg)
      · exact hg ((hMa _ _ _ _).1 h.2.1)
    have hg' : i ∉ k.gone := fun h => hg (.inl h)
    have hok : ok x := by by_contra h; exact hg (.inr h)
    have hs := ht.held i hi hiC
    by_cases ha : x.isLeft ∧ (i, run) ∈ k.started
    · obtain ⟨t, hst⟩ := (ht.started i hi run).1 ha.2
      exact stop (answer_step_stop _ _ _ _ _ fun h => h.2.2 ha.1 t hst) (joint_step_again Ms b ok G i run x k gs hi hg hs ha)
    refine ⟨(sample S.coins).bind fun c => (runOn i run x c (ga.state i)).bind fun a =>
      .ret ((some a.1, ga.after i run x a), (some a.1, k.after i run x a, gs)), ?_, ?_, ?_⟩
    · rw [answer_step_run Ma i run x ga ⟨fun h => hg' ((ht.gone i hi hiC).2 h), (hMa _ _ _ _).2 hok,
        fun hl t h => ha ⟨hl, (ht.started i hi run).2 ⟨t, h⟩⟩⟩]
      simp only [Prog.map_bind']; rfl
    · rw [joint_step_run Ms b ok G i run x k gs hi hg hs ha]
      simp only [Prog.map_bind']; rfl
    · exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun c _ =>
        Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun a _ => .inl ⟨rfl, ht.after_in hi hiC run x a⟩
  · have ca : ¬ ga.log.Corrupt i := fun h => hd ⟨i, hi, h⟩
    have cs : ¬ gs.log.Corrupt i := fun h => hi ((ht.corrupt_s hd i).1 h)
    rw [joint_step_out Ms b ok G i run x k gs hi] at stop ⊢
    by_cases hc : ok x ∧ (x.isLeft → ∀ t, ¬ ga.log.Started i run t)
    · refine ⟨(sample S.coins).bind fun c => (runOn i run x c (ga.state i)).bind fun a =>
        .ret ((some a.1, ga.after i run x a), (some a.1, k, gs.after i run x a)), ?_, ?_, ?_⟩
      · rw [answer_step_run Ma i run x ga ⟨ca, (hMa _ _ _ _).2 hc.1, hc.2⟩]
        simp only [Prog.map_bind']; rfl
      · rw [answer_step_run Ms i run x gs ⟨cs, (hMs _ _ _ _).2 hc.1, fun hl t h => hc.2 hl t ((ht.started_s i run t).1 h).2⟩,
          ht.out i hi]
        simp only [Prog.map_bind']; rfl
      · exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun c _ =>
          Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun a _ => .inl ⟨rfl, ht.after_out hi run x a⟩
    · refine stop (answer_step_stop _ _ _ _ _ fun h => hc ⟨(hMa _ _ _ _).1 h.2.1, h.2.2⟩) ?_
      rw [answer_step_stop Ms i run x gs fun h => hc ⟨(hMs _ _ _ _).1 h.2.1,
        fun hl t h' => h.2.2 hl t ((ht.started_s i run t).2 ⟨hi, h'⟩)⟩]
      rfl
end Common.Threshold

/-! ## Logs that differ by the events of the machines of a set -/
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- No machine has announced a key. -/
def Log.Keyless (w : Log S) : Prop := ∀ i run k, ¬ w.Noted i run (.key k)
/-- The second log is the first less the steps of the machines of `G`, with the same corrupt machines. -/
structure Less (G : Finset τ.Id) (wa ws : Log S) : Prop where
  pub : ws.pub = wa.pub
  corrupt : ∀ i, ws.Corrupt i ↔ wa.Corrupt i
  step : ∀ i run x o n, Event.step i run x o n ∈ ws.events ↔ i ∉ G ∧ Event.step i run x o n ∈ wa.events
namespace Less
variable {G : Finset τ.Id} {wa ws : Log S}
theorem started (L : Less G wa ws) {i run t} : ws.Started i run t ↔ i ∉ G ∧ wa.Started i run t := by
  simp only [Log.Started, L.step]; exact ⟨fun ⟨o, n, hi, h⟩ => ⟨hi, o, n, h⟩, fun ⟨hi, o, n, h⟩ => ⟨o, n, hi, h⟩⟩
theorem noted (L : Less G wa ws) {i run y} : ws.Noted i run y ↔ i ∉ G ∧ wa.Noted i run y := by
  simp only [Log.Noted, L.step]
  exact ⟨fun ⟨x, o, n, ⟨hi, h⟩, hy⟩ => ⟨hi, x, o, n, h, hy⟩, fun ⟨hi, x, o, n, h, hy⟩ => ⟨x, o, n, ⟨hi, h⟩, hy⟩⟩
theorem party (L : Less G wa ws) {c : τ.Card} {P : τ.Id → Prop} : ws.Party c P ↔ wa.Party c P := by
  simp only [Log.Party, L.pub]
theorem honest (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) {h : Holding τ} {c : τ.Card} :
    M.Honest ws h c ↔ M.Honest wa h c := by
  simp only [Model.Honest, hm, false_and, not_false_eq_true, and_true, L.party, L.corrupt]
theorem enough (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) {h : Holding τ} {P P' : τ.Card → Prop}
    (hP : ∀ c, P c → P' c) (e : M.Enough ws h P) : M.Enough wa h P' := by
  refine le_trans e (card_le_card fun x hx => ?_)
  rw [mem_filter] at hx ⊢
  exact ⟨hx.1, hx.2.imp (hP x) fun h => by rwa [L.honest M hm] at h⟩
theorem agreed (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) {strict : Bool} {h : Holding τ} {new : Committee τ}
    (a : M.Agreed ws strict h new) : M.Agreed wa strict h new := by
  obtain ⟨aux, a⟩ := a
  refine ⟨aux, ?_⟩
  have hp (c : τ.Card) (p : ws.Party c fun i => ∃ run, ws.Started i run (.reshare h new aux)) :
      wa.Party c fun i => ∃ run, wa.Started i run (.reshare h new aux) := by
    obtain ⟨i, hi, run, hs⟩ := p; exact ⟨i, L.pub ▸ hi, run, (L.started.1 hs).2⟩
  cases strict
  · obtain ⟨c, hc, p⟩ := a; exact ⟨c, hc, hp c p⟩
  · exact L.enough M hm hp a
theorem reach (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) {strict : Bool} {h₀ h : Holding τ}
    (r : M.Reach ws strict h₀ h) : M.Reach wa strict h₀ h := by
  induction r with
  | first => exact .first
  | next _ a ih => exact .next ih (L.agreed M hm a)
theorem line (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) {strict : Bool} {h₀ h : Holding τ}
    (r : M.Line ws strict h₀ h) : M.Line wa strict h₀ h := by
  induction r with
  | first => exact .first
  | next _ a hc' ha' ih =>
    refine .next ih (L.agreed M hm a) hc' ?_
    obtain ⟨i, hi, run, aux', hs, hn⟩ := ha'
    exact ⟨i, L.pub ▸ hi, run, aux', (L.started.1 hs).2, (L.noted.1 hn).2⟩
/-- A machine whose card is honest is not in `G`, when all of `G` is corrupt. -/
theorem out_of (M : Model S) (hm : ¬ M.mobile) (hG : ∀ i ∈ G, wa.Corrupt i) {h : Holding τ} {c : τ.Card}
    (hc : M.Honest wa h c) {i : τ.Id} (hi : S.card wa.pub i = c) : i ∉ G :=
  fun hi' => hc.2 ⟨i, hi, hG i hi', by simp [hm]⟩
theorem born (L : Less G wa ws) (hk : wa.Keyless) {h : Holding τ} (b : wa.Born h) : ws.Born h := by
  rcases b with b | ⟨c, hc, i, hi, run, aux, hs, hn⟩
  · exact .inl (L.pub ▸ b)
  · exact absurd hn (hk i run h.key)
theorem protects (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) (hk : wa.Keyless) {strict : Bool}
    {h₀ : Holding τ} (p : M.Protects wa strict h₀) : M.Protects ws strict h₀ :=
  ⟨L.born hk p.1, fun h r => by
    have := p.2 h (L.reach M hm r)
    unfold Model.Fit at this ⊢
    simpa only [L.honest M hm] using this⟩
theorem answered_of_honest (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) (hG : ∀ i ∈ G, wa.Corrupt i)
    {h : Holding τ} {c : τ.Card} {r : Request τ} (hh : M.Honest wa h c) (e : wa.Answered c r) : ws.Answered c r := by
  obtain ⟨y, i, hi, run, hs, hn⟩ := e
  have hiG := out_of M hm hG hh hi
  exact ⟨y, i, L.pub.symm ▸ hi, run, L.started.2 ⟨hiG, hs⟩, L.noted.2 ⟨hiG, hn⟩⟩
theorem echoed (L : Less G wa ws) {c : τ.Card} {r : Request τ} (e : ws.Echoed c r) : wa.Echoed c r := by
  intro x hx; obtain ⟨i, hi, run, hn⟩ := e x hx; exact ⟨i, L.pub ▸ hi, run, (L.noted.1 hn).2⟩
theorem echoed_of_honest (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) (hG : ∀ i ∈ G, wa.Corrupt i) {h : Holding τ}
    {c : τ.Card} {r : Request τ} (hh : M.Honest wa h c) (e : wa.Echoed c r) : ws.Echoed c r := by
  intro x hx; obtain ⟨i, hi, run, hn⟩ := e x hx
  exact ⟨i, L.pub.symm ▸ hi, run, L.noted.2 ⟨out_of M hm hG hh hi, hn⟩⟩
/-- Excuses in the second log are excuses in the first. -/
theorem trivial (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) (hG : ∀ i ∈ G, wa.Corrupt i)
    {d d' : τ.Card → Request τ → Prop} (hd : ∀ c r, d c r → d' c r) {exact : Bool} {h : Holding τ} {m : τ.Msg}
    {l : Fin 5} (t : M.Trivial ws d exact h m l) : M.Trivial wa d' exact h m l := by
  have hx (r : Request τ) (third : Bool) (e : exact → ∀ c, M.Honest ws h c → ws.Answered c r →
      c ∈ r.signers ∧ (third → ws.Echoed c r)) : exact → ∀ c, M.Honest wa h c → wa.Answered c r →
      c ∈ r.signers ∧ (third → wa.Echoed c r) := fun hx c hh ha => by
    obtain ⟨hs, he⟩ := e hx c ((L.honest M hm).2 hh) (L.answered_of_honest M hm hG hh ha)
    exact ⟨hs, fun t => L.echoed (he t)⟩
  fin_cases l
  · obtain ⟨r, hr, c, hc, e⟩ := t; exact ⟨r, hr, c, hc, hd c r e⟩
  · exact L.enough M hm (fun c ⟨r, hr, e⟩ => ⟨r, hr, hd c r e⟩) t
  · obtain ⟨r, hr, e⟩ := t; exact ⟨r, hr, L.enough M hm (fun c => hd c r) e⟩
  · obtain ⟨r, hr, e, a, x⟩ := t
    exact ⟨r, hr, L.enough M hm (fun c => hd c r) e, fun c hc hh hE =>
      hd c r (a c hc ((L.honest M hm).2 hh) (L.echoed_of_honest M hm hG hh hE)), hx r true x⟩
  · obtain ⟨r, hr, e, a, x⟩ := t
    exact ⟨r, hr, L.enough M hm (fun c => hd c r) e, fun c hc hh => hd c r (a c hc ((L.honest M hm).2 hh)),
      hx r false x⟩
theorem new (L : Less G wa ws) (M : Model S) (hm : ¬ M.mobile) (hG : ∀ i ∈ G, wa.Corrupt i)
    {d d' : τ.Card → Request τ → Prop} (hd : ∀ c r, d c r → d' c r) {exact : Bool} {l : Fin 5} {f : Forgery τ}
    (n : M.New wa d' exact l f) : M.New ws d exact l f :=
  fun h hl t => n h (L.line M hm hl) (L.trivial M hm hG hd t)
theorem approved (L : Less G wa ws) {c : τ.Card} {r : Request τ} (a : ws.Approved c r) : wa.Approved c r := by
  obtain ⟨i, hi, run, hs⟩ := a; exact ⟨i, L.pub ▸ hi, run, (L.started.1 hs).2⟩
theorem released (L : Less G wa ws) {y : τ.Mark} {c : τ.Card} {r : Request τ} (a : ws.Released y c r) :
    wa.Released y c r := by
  obtain ⟨i, hi, run, hs, hn⟩ := a; exact ⟨i, L.pub ▸ hi, run, (L.started.1 hs).2, (L.noted.1 hn).2⟩
theorem answered (L : Less G wa ws) {c : τ.Card} {r : Request τ} (a : ws.Answered c r) : wa.Answered c r := by
  obtain ⟨y, a⟩ := a; exact ⟨y, L.released a⟩
end Less

/-- At the end of a run that stays within `G` and corrupts all of it, the logs differ by the events of `G`. -/
theorem Tracks.less {C G : Finset τ.Id} {ga gs : Config S} {k : Kept S} (ht : Tracks C G ga k gs) (hd : ¬ Diverged G ga)
    (hG : ∀ i ∈ G, ga.log.Corrupt i) : Less G ga.log gs.log :=
  ⟨ht.pub, fun i => (ht.corrupt_s hd i).trans ⟨hG i, Tracks.corrupt_a hd⟩, ht.step_s⟩
end Common.Threshold

/-! ## The reduction plays the game that it claims -/
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

theorem Diverged.stays {G : Finset τ.Id} (M : Model S) (x : Move S) (g : Config S) (hd : Diverged G g) :
    Leaves (fun r => Diverged G r.2) (M.answer x g) :=
  (answer_grows M x g).mono fun _ h => let ⟨i, hi, hc⟩ := hd; ⟨i, hi, h.2 _ hc⟩

theorem simulate [IsEmpty S.Ask] (Ma Ms : Model S) (b : Bool) (ok : Command τ ⊕ S.In → Prop) (C G : Finset τ.Id)
    (hCG : C ⊆ G) (hMa : ∀ w i run x, Ma.allows w i run x ↔ ok x) (hMs : ∀ w i run x, Ms.allows w i run x ↔ ok x)
    (hca : ∀ w i, Ma.corruptible w i ↔ b = true) (hbC : b = true → C = ∅) (A : Adversary S α) (K₁ K₂ : Goal S α)
    (hK : ∀ a ga k gs, Tracks C G ga k gs → ¬ Diverged G ga → (K₁ a ga).Le (K₂ a gs))
    (hB : ∀ a ga, Diverged G ga → (K₁ a ga).Never) :
    (Ma.game C K₁ A).Le (Ms.game G K₂ (guess b ok C G A)) := by
  simp only [Model.game, Model.play, guess, Prog.bind_eq, Prog.bind_assoc]
  refine Prog.Le.bind fun x => ?_
  obtain ⟨pub, state, shared⟩ := x
  simp only [serve_map, Prog.serve_serve, Prog.bind_map']
  have hin : (fun i => if i ∈ C then (if i ∈ G then some (state i) else none) else none) =
      fun i => if i ∈ C then some (state i) else none := by
    funext i; by_cases h : i ∈ C
    · simp [h, hCG h]
    · simp [h]
  rw [hin]
  refine Prog.Le.serve_sim (Ma.answer) (Ms.joint b ok G) (fun ga s => Tracks C G ga s.1 s.2) (Diverged G)
    (fun x ga s ht hd => ?_) (fun x ga hd => Diverged.stays Ma x ga hd) (fun a ga => K₁ a ga) (fun a s => K₂ a s.2)
    (fun a ga s ht hd => hK a ga s.1 s.2 ht hd) hB _ _ _ (.inl ?_)
  · cases x with
    | oracle o => exact agree_oracle Ma Ms b ok C G o ga s.1 s.2 ht
    | step i run y => exact agree_step Ma Ms b ok hMa hMs i run y ht hd
    | corrupt i => exact agree_corrupt Ma Ms b ok C G hca hbC i ga s.1 s.2 ht
    | ideal c a => exact isEmptyElim a
  · refine ⟨rfl, rfl, fun i _ => rfl, fun i hi hiC => by simp [hi, hiC], fun i hi => ⟨by simp [hi], ?_⟩,
      fun i hi hiC => ?_, fun i hi run => ?_, fun e => ?_⟩
    · simp [Log.Corrupt, hi]
    · simp [Log.Corrupt, hiC]
    · simp [Log.Started]
    · simp only [List.mem_map, Finset.mem_toList]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact .inr ⟨i, hi, rfl⟩
      · rintro (⟨⟨i, hi, rfl⟩, hw⟩ | ⟨i, hi, rfl⟩)
        · exact absurd (hCG hi) hw
        · exact ⟨i, hi, rfl⟩
end Common.Threshold

/-! ## Counting the corrupt machines, and a union bound -/
namespace Common.Threshold
open Classical Finset Function MeasureTheory
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The machines that are corrupt. -/
def Log.corrupted [Fintype τ.Id] (w : Log S) : Finset τ.Id := univ.filter w.Corrupt
def Move.isCorrupt : Move S → Bool | .corrupt _ => true | _ => false
theorem Log.mem_corrupted [Fintype τ.Id] (w : Log S) (i : τ.Id) : i ∈ w.corrupted ↔ w.Corrupt i := by
  simp [Log.corrupted]
theorem Log.corrupt_add (w : Log S) (e : Event S) (i : τ.Id) : (w.add e).Corrupt i ↔ e = .corrupt i ∨ w.Corrupt i := by
  simp only [Log.Corrupt, Log.add, List.mem_cons]; exact ⟨fun h => h.imp Eq.symm id, fun h => h.imp Eq.symm id⟩

theorem answer_corrupts [Fintype τ.Id] (M : Model S) (x : Move S) (g : Config S) :
    Leaves (fun r => #r.2.log.corrupted ≤ #g.log.corrupted + x.isCorrupt.toNat) (M.answer x g) := by
  have same (w : Log S) (e : Event S) (he : ∀ i, e ≠ .corrupt i) : (w.add e).corrupted = w.corrupted := by
    ext i; rw [Log.mem_corrupted, Log.mem_corrupted, Log.corrupt_add]
    exact ⟨fun h => h.resolve_left (he i), .inr⟩
  cases x with
  | oracle o => exact Leaves.map _ (Leaves.of_forall (fun _ => by simp) _)
  | step i run y =>
    simp only [Model.answer]; split_ifs
    · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun c _ =>
        Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ?_
      show #(g.log.add _).corrupted ≤ _
      rw [same _ _ fun j h => by cases h]; simp
    · show #g.log.corrupted ≤ _; simp
  | corrupt i =>
    simp only [Model.answer]; split_ifs
    · show #(g.log.add (.corrupt i)).corrupted ≤ #g.log.corrupted + 1
      refine le_trans (card_le_card (t := insert i g.log.corrupted) fun j hj => ?_) (card_insert_le _ _)
      rw [Log.mem_corrupted, Log.corrupt_add] at hj
      rw [mem_insert, Log.mem_corrupted]
      exact hj.imp (fun h => by cases h; rfl) id
    · show #g.log.corrupted ≤ _; simp
  | ideal c a =>
    simp only [Model.answer]; split_ifs
    · exact Leaves.map _ (Leaves.of_forall (fun _ => by simp [Move.isCorrupt]) _)
    · show #g.log.corrupted ≤ _; simp

theorem serve_corrupts [Fintype τ.Id] (M : Model S) (p : Prog (Move S) Move.Reply α) (m : ℕ) (g : Config S)
    (hp : p.Calls (fun | .corrupt _ => true | _ => false) m) :
    Leaves (fun r => #r.2.log.corrupted ≤ #g.log.corrupted + m) (p.serve M.answer g) := by
  induction p generalizing m g with
  | ret a => show _ ≤ _; simp
  | draw d f ih => exact fun b => ih b m g (hp b)
  | ask x f ih =>
    have e : ((fun | .corrupt _ => true | _ => false : Move S → Bool) x).toNat = x.isCorrupt.toNat := by
      cases x <;> rfl
    have h1 := hp.1; rw [e] at h1
    refine Leaves.bind (answer_corrupts M x g) fun r hr => ?_
    have h2 := hp.2 r.1; rw [e] at h2
    refine (ih r.1 _ r.2 h2).mono fun r' h => ?_
    omega

theorem toOuterMeasure_le_one {β : Type} (μ : PMF β) (s : Set β) : μ.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self s μ x).trans_eq μ.tsum_coe
/-- A union bound: if each result that meets `P` meets one of the `Qs i`, the chance of `P` is at most the sum. -/
theorem pr_le_sum {Q : Type} {R : Q → Type} {β ι : Type} (E : Env Q R) (q : Prog Q R β) {L : β → Prop} (hq : Leaves L q)
    (P : β → Prop) (Qs : ι → β → Prop) (s : Finset ι) (h : ∀ b, L b → P b → ∃ i ∈ s, Qs i b) :
    E.Pr (q.bind fun b => .ret (P b)) ≤ ∑ i ∈ s, E.Pr (q.bind fun b => .ret (Qs i b)) := by
  refine (Prog.Le.pr E (Prog.Le.bind_leaves hq fun b hb => Prog.Le.ret (P' := ∃ i ∈ s, Qs i b) (h b hb))).trans ?_
  have key (F : β → Prop) : E.Pr (q.bind fun b => .ret (F b)) = ((E.law q).toOuterMeasure {b | F b}).toReal := by
    rw [Env.Pr, ← Prog.map_eq, Env.law_map, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 2; ext b; simp
  simp only [key]
  have fin (F : β → Prop) : (E.law q).toOuterMeasure {b | F b} ≠ ⊤ :=
    ((toOuterMeasure_le_one _ _).trans_lt ENNReal.one_lt_top).ne
  rw [← ENNReal.toReal_sum fun i _ => fin _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i _ => fin _) ?_
  refine le_trans (OuterMeasureClass.measure_mono _ fun b hb => ?_) (measure_biUnion_finset_le s fun i => {b | Qs i b})
  obtain ⟨i, hi, hq⟩ := hb; exact Set.mem_biUnion hi hq
end Common.Threshold

/-! ## No key is announced under a dealer -/
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

theorem Leaves.serve_fst {Q Q' β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ))
    (p : Prog Q R β) (hp : Leaves P p) (s : σ) : Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b) s
  | ask x f ih => exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ih r.1 (hp r.1) r.2

theorem answer_keyless (M : Model S) (hD : S.Dealt) (x : Move S) (g : Config S) (hk : g.log.Keyless) :
    Leaves (fun r => r.2.log.Keyless) (M.answer x g) := by
  cases x with
  | oracle o => exact Leaves.map _ (Leaves.of_forall (fun _ => hk) _)
  | step i run y =>
    simp only [Model.answer]; split_ifs
    · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun c _ =>
        Leaves.bind (Leaves.serve_fst _ _ (hD i run y c (g.state i)) _) fun r hr => ?_
      intro j run' k ⟨x', o, n, he, hn⟩
      rcases List.mem_cons.1 he with he | he
      · cases he; exact hr k hn
      · exact hk j run' k ⟨x', o, n, he, hn⟩
    · exact hk
  | corrupt i =>
    simp only [Model.answer]; split_ifs
    · intro j run' k ⟨x', o, n, he, hn⟩
      rcases List.mem_cons.1 he with he | he
      · cases he
      · exact hk j run' k ⟨x', o, n, he, hn⟩
    · exact hk
  | ideal c a =>
    simp only [Model.answer]; split_ifs
    · exact Leaves.map _ (Leaves.of_forall (fun _ => hk) _)
    · exact hk
theorem serve_keyless (M : Model S) (hD : S.Dealt) (p : Prog (Move S) Move.Reply α) (g : Config S) (hk : g.log.Keyless) :
    Leaves (fun r => r.2.log.Keyless) (p.serve M.answer g) :=
  Leaves.serve M.answer (fun x g hk => answer_keyless M hD x g hk) p g hk

/-! ## Adaptive from static -/
theorem line_static (f : Committee τ → ℕ) {w : Log S} {s : Bool} {h₀ h : Holding τ}
    (r : (Model.static f : Model S).Line w s h₀ h) : (Model.adaptive f : Model S).Line w s h₀ h := by
  induction r with
  | first => exact .first
  | next _ a hc ha ih => exact .next ih a hc ha
theorem protects_adaptive (f : Committee τ → ℕ) {w : Log S} {s : Bool} {h : Holding τ}
    (p : (Model.adaptive f : Model S).Protects w s h) : (Model.static f : Model S).Protects w s h :=
  ⟨p.1, fun h' r => p.2 h' (by
    induction r with
    | first => exact .first
    | next _ a ih => exact .next ih a)⟩
/-- A win that the adaptive model counts is one that the static model counts, on the same log. -/
theorem new_adaptive (f : Committee τ → ℕ) {w : Log S} {d : τ.Card → Request τ → Prop} {exact : Bool} {l : Fin 5}
    {f' : Forgery τ} (n : (Model.adaptive f : Model S).New w d exact l f') : (Model.static f : Model S).New w d exact l f' :=
  fun h hl t => n h (line_static f hl) t
theorem guess_forged [Fintype τ.Id] [IsEmpty S.Ask] (f : Committee τ → ℕ) (E : Env O RO) (A : Adversary S (Forgery τ))
    (n : ℕ) (l : Fin 5) (hD : S.Dealt) (hA : A.Corrupts n) (P : Model S → Log S → Forgery τ → Prop)
    (hP : ∀ (G : Finset τ.Id) (wa ws : Log S) (f' : Forgery τ), Less G wa ws → (∀ i ∈ G, wa.Corrupt i) →
      P (.adaptive f) wa f' → P (.static f) ws f') :
    (Model.adaptive f : Model S).adv E ∅ ((Model.adaptive f : Model S).forged l (P (.adaptive f))) A ≤
      ∑ G ∈ (univ : Finset (Finset τ.Id)).filter (#· ≤ n),
        (Model.static f : Model S).adv E G ((Model.static f : Model S).forged l (P (.static f)))
          (guess true (fun _ => True) ∅ G A) := by
  set Ma : Model S := .adaptive f
  set Ms : Model S := .static f
  have hma : ¬ Ma.mobile := id
  have hms : ¬ Ms.mobile := id
  let q : Prog O RO ((Forgery τ × Config S) × Prop) := (Ma.play ∅ A).bind fun r =>
    (fun v => (r, v)) <$> S.verify r.2.log.pub r.1.origin.key r.1.msg r.1.sig
  let F (b : (Forgery τ × Config S) × Prop) : Prop :=
    (b.2 ∧ Ma.Protects b.1.2.log (strictAt l) b.1.1.origin) ∧ P Ma b.1.2.log b.1.1
  let Good (G : Finset τ.Id) (g : Config S) : Prop := (∀ i, g.log.Corrupt i ↔ i ∈ G) ∧ g.log.Keyless
  have hgame : Ma.game ∅ (Ma.forged l (P Ma)) A = q.bind fun b => .ret (F b) := by
    simp only [q, F, Model.game, Model.forged, Model.valid, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind_assoc,
      Prog.bind_ret_left]
  have hgood (G : Finset τ.Id) : q.bind (fun b => .ret (F b ∧ Good G b.1.2)) = Ma.game ∅ (fun f' g =>
      (Ma.valid g.log l f').bind fun ok => .ret ((ok ∧ P Ma g.log f') ∧ Good G g)) A := by
    simp only [q, F, Model.game, Model.valid, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind_assoc,
      Prog.bind_ret_left]
  have hL : Leaves (fun b : (Forgery τ × Config S) × Prop => #b.1.2.log.corrupted ≤ n ∧ b.1.2.log.Keyless) q := by
    refine Leaves.bind (P := fun r : Forgery τ × Config S => #r.2.log.corrupted ≤ n ∧ r.2.log.Keyless) ?_
      fun r hr => Leaves.map _ ((Leaves.of_forall (fun _ => trivial) _).mono fun _ _ => hr)
    refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun x _ => ?_
    obtain ⟨pub, state, shared⟩ := x
    have h1 := serve_corrupts Ma (A (pub, fun i => if i ∈ (∅ : Finset τ.Id) then some (state i) else none)) n
      ⟨⟨pub, (∅ : Finset τ.Id).toList.map .corrupt⟩, state, shared⟩ (hA _)
    have h2 := serve_keyless Ma hD (A (pub, fun i => if i ∈ (∅ : Finset τ.Id) then some (state i) else none))
      ⟨⟨pub, (∅ : Finset τ.Id).toList.map .corrupt⟩, state, shared⟩ (fun i run k ⟨x, o, n, he, _⟩ => by simp at he)
    refine (h1.and h2).mono fun r ⟨c, k⟩ => ⟨?_, k⟩
    have : (⟨pub, (∅ : Finset τ.Id).toList.map .corrupt⟩ : Log S).corrupted = ∅ := by
      ext i; simp [Log.mem_corrupted, Log.Corrupt]
    rw [this] at c; simpa using c
  unfold Model.adv
  rw [hgame]
  refine (pr_le_sum E q hL F (fun G b => F b ∧ Good G b.1.2) ((univ : Finset (Finset τ.Id)).filter (#· ≤ n)) fun b hb hF =>
    ⟨b.1.2.log.corrupted, by simp only [Finset.mem_filter, mem_univ, true_and]; exact hb.1, hF, fun i => (Log.mem_corrupted _ _).symm, hb.2⟩).trans ?_
  refine Finset.sum_le_sum fun G _ => ?_
  rw [hgood]
  refine Prog.Le.pr E (simulate Ma Ms true (fun _ => True) ∅ G (Finset.empty_subset G) (fun _ _ _ _ => Iff.rfl)
    (fun _ _ _ _ => Iff.rfl)
    (fun _ _ => by simp [Ma, Model.adaptive]) (fun _ => rfl) A _ _ ?_ ?_)
  · intro f' ga k gs ht hd
    simp only [Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left, ht.pub]
    refine Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨hv, hp⟩, hP'⟩, hc, hk⟩ => ?_
    have hG : ∀ i ∈ G, ga.log.Corrupt i := fun i hi => (hc i).2 hi
    have L := ht.less hd hG
    exact ⟨⟨hv, L.protects Ms hms hk (protects_adaptive f hp)⟩, hP G _ _ f' L hG hP'⟩
  · intro f' ga hd
    refine Prog.Never.bind (Leaves.of_forall (fun ok => Prog.Never.ret fun ⟨_, hc, _⟩ => ?_) _)
    obtain ⟨i, hi, h⟩ := hd; exact hi ((hc i).1 h)
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function

theorem Proof.guessing : Guessing := by
  intro τ O RO S _ _ f E A n l hD hA
  have hms : ¬ (Model.static f : Model S).mobile := fun h => h
  refine ⟨?_, ?_, ?_⟩
  · exact guess_forged f E A n l hD hA (fun M w f' => M.New w w.Approved false l f')
      (fun G wa ws f' L hG nw => L.new _ hms hG (fun c r a => L.approved a) (new_adaptive f nw))
  · exact guess_forged f E A n l hD hA (fun M w f' => M.New w w.Answered true l f')
      (fun G wa ws f' L hG nw => L.new _ hms hG (fun c r a => L.answered a) (new_adaptive f nw))
  · exact guess_forged f E A n l hD hA (fun M w f' => ∀ y, M.New w (w.Released y) true l f')
      (fun G wa ws f' L hG nw y => L.new _ hms hG (fun c r a => L.released a) (new_adaptive f (nw y)))
end Common.Threshold

/-! ## Level 1 from level 0 -/
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- No resharing has started. -/
def Log.Unmoved (w : Log S) : Prop := ∀ i run h new aux, ¬ w.Started i run (.reshare h new aux)
theorem answer_fixed (c₀ : Committee τ) (x : Move S) (g : Config S) (hu : g.log.Unmoved) :
    Leaves (fun r => r.2.log.Unmoved ∧ ∀ i, r.2.log.Corrupt i ↔ g.log.Corrupt i) ((Model.fixed c₀ : Model S).answer x g) := by
  cases x with
  | oracle o => exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu, fun _ => Iff.rfl⟩) _)
  | step i run y =>
    simp only [Model.answer]; split_ifs with hc
    · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun c _ =>
        Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun r _ => ⟨?_, fun j => ?_⟩
      · intro j run' h new aux ⟨o, n, he⟩
        rcases List.mem_cons.1 he with he | he
        · simp only [Event.step.injEq] at he
          obtain ⟨rfl, rfl, rfl, -, -⟩ := he
          exact hc.2.1
        · exact hu j run' h new aux ⟨o, n, he⟩
      · show (g.log.add _).Corrupt j ↔ _
        rw [Log.corrupt_add]; simp
    · exact ⟨hu, fun _ => Iff.rfl⟩
  | corrupt i =>
    simp only [Model.answer]; split_ifs with hc
    · exact absurd hc.1 id
    · exact ⟨hu, fun _ => Iff.rfl⟩
  | ideal c a =>
    simp only [Model.answer]; split_ifs
    · exact Leaves.map _ (Leaves.of_forall (fun _ => ⟨hu, fun _ => Iff.rfl⟩) _)
    · exact ⟨hu, fun _ => Iff.rfl⟩
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

theorem serve_fixed (c₀ : Committee τ) (p : Prog (Move S) Move.Reply α) (g : Config S) (C : Finset τ.Id)
    (h : g.log.Unmoved ∧ ∀ i, g.log.Corrupt i ↔ i ∈ C) :
    Leaves (fun r => r.2.log.Unmoved ∧ ∀ i, r.2.log.Corrupt i ↔ i ∈ C) (p.serve (Model.fixed c₀ : Model S).answer g) :=
  Leaves.serve (B := fun g' : Config S => g'.log.Unmoved ∧ ∀ i, g'.log.Corrupt i ↔ i ∈ C) _
    (fun x g' h' => (answer_fixed c₀ x g' h'.1).mono fun _ hr => ⟨hr.1, fun i => (hr.2 i).trans (h'.2 i)⟩) p g h

/-- In a log with no resharing, the holdings that a key reached are its origin alone. -/
theorem Log.Unmoved.reach {M : Model S} {w : Log S} (hu : w.Unmoved) {h₀ h : Holding τ}
    (r : M.Reach w false h₀ h) : h = h₀ := by
  induction r with
  | first => rfl
  | next _ a ih =>
    obtain ⟨aux, c, -, i, -, run, hs⟩ := a; exact absurd hs (hu i run _ _ aux)
theorem Log.Unmoved.line {M : Model S} {w : Log S} (hu : w.Unmoved) {s : Bool} {h₀ h : Holding τ}
    (r : M.Line w s h₀ h) : h = h₀ := by
  induction r with
  | first => rfl
  | next _ _ _ ha ih => obtain ⟨i, -, run, aux, hs, -⟩ := ha; exact absurd hs (hu i run _ _ aux)
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}

/-- The machines outside `C` that took part in a request for the message under the holding. -/
def takers [Fintype τ.Id] (C : Finset τ.Id) (d : Log S → τ.Card → Request τ → Prop) (w : Log S) (h : Holding τ)
    (m : τ.Msg) : Finset τ.Id :=
  univ.filter fun i => i ∉ C ∧ ∃ r : Request τ, (r.share = h ∧ r.msg = m) ∧ d w (S.card w.pub i) r

theorem levelUp_forged [Fintype τ.Id] [IsEmpty S.Ask] (c₀ : Committee τ) (E : Env O RO) (C : Finset τ.Id)
    (A : Adversary S (Forgery τ)) (hD : S.Dealt) (hinj : ∀ p, Injective (S.card p))
    (him : ∀ p, univ.image (S.card p) = c₀.parties) (hC : #C + 1 ≤ c₀.T) (hT : c₀.T ≤ #c₀.parties)
    (d : Log S → τ.Card → Request τ → Prop) (exact : Bool)
    (hd : ∀ (D : Finset τ.Id) (ga gs : Config S) (k : Kept S), Tracks C (C ∪ D) ga k gs → ¬ Diverged (C ∪ D) ga →
      ∀ c r, d gs.log c r → ∃ i, S.card gs.log.pub i = c ∧ i ∉ C ∪ D ∧ d ga.log c r) :
    (Model.fixed c₀ : Model S).adv E C ((Model.fixed c₀ : Model S).forged 1 fun w => (Model.fixed c₀ : Model S).New w (d w) exact 1) A ≤
      ∑ D ∈ (univ.filter (· ∉ C)).powersetCard (c₀.T - 1 - #C), (Model.fixed c₀ : Model S).adv E (C ∪ D)
        ((Model.fixed c₀ : Model S).forged 0 fun w => (Model.fixed c₀ : Model S).New w (d w) exact 0)
        (guess false Model.noResharing C (C ∪ D) A) := by
  set M : Model S := .fixed c₀
  have hm : ¬ M.mobile := id
  let q : Prog O RO ((Forgery τ × Config S) × Prop) := (M.play C A).bind fun r =>
    (fun v => (r, v)) <$> S.verify r.2.log.pub r.1.origin.key r.1.msg r.1.sig
  let F (b : (Forgery τ × Config S) × Prop) : Prop :=
    (b.2 ∧ M.Protects b.1.2.log true b.1.1.origin) ∧ M.New b.1.2.log (d b.1.2.log) exact 1 b.1.1
  let L (g : Config S) : Prop := g.log.Keyless ∧ g.log.Unmoved ∧ ∀ i, g.log.Corrupt i ↔ i ∈ C
  let X (b : Forgery τ × Config S) := takers C d b.2.log b.1.origin b.1.msg
  have hgame : M.game C (M.forged 1 fun w => M.New w (d w) exact 1) A = q.bind fun b => .ret (F b) := by
    simp only [q, F, Model.game, Model.forged, Model.valid, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind_assoc,
      Prog.bind_ret_left]; rfl
  have hgood (D : Finset τ.Id) : q.bind (fun b => .ret (F b ∧ L b.1.2 ∧ X b.1 ⊆ D)) = M.game C (fun f' g =>
      (M.valid g.log 1 f').bind fun ok => .ret ((ok ∧ M.New g.log (d g.log) exact 1 f') ∧ L g ∧ X (f', g) ⊆ D)) A := by
    simp only [q, F, Model.game, Model.valid, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind_assoc,
      Prog.bind_ret_left]; rfl
  have hL : Leaves (fun b : (Forgery τ × Config S) × Prop => L b.1.2) q := by
    refine Leaves.bind (P := fun r : Forgery τ × Config S => L r.2) ?_
      fun r hr => Leaves.map _ ((Leaves.of_forall (fun _ => trivial) _).mono fun _ _ => hr)
    refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun x _ => ?_
    obtain ⟨pub, state, shared⟩ := x
    have h0 : (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ : Config S).log.Keyless ∧
        (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ : Config S).log.Unmoved ∧
        ∀ i, (⟨⟨pub, C.toList.map .corrupt⟩, state, shared⟩ : Config S).log.Corrupt i ↔ i ∈ C :=
      ⟨fun i run k ⟨x, o, n, he, _⟩ => by simp at he, fun i run h new aux ⟨o, n, he⟩ => by simp at he,
        fun i => by simp [Log.Corrupt]⟩
    have h1 := serve_keyless M hD (A (pub, fun i => if i ∈ C then some (state i) else none)) _ h0.1
    have h2 := serve_fixed c₀ (A (pub, fun i => if i ∈ C then some (state i) else none)) _ C h0.2
    exact (h1.and h2).mono fun r ⟨k, u⟩ => ⟨k, u⟩
  unfold Model.adv
  rw [hgame]
  refine (pr_le_sum E q hL F (fun D b => F b ∧ L b.1.2 ∧ X b.1 ⊆ D) ((univ.filter (· ∉ C)).powersetCard (c₀.T - 1 - #C))
    fun b hb hF => ?_).trans ?_
  · -- the guessed set: the takers, made up to T - 1 - #C machines outside C
    have hF' := hF
    have hb' := hb
    obtain ⟨⟨-, hp⟩, hn⟩ := hF
    obtain ⟨-, -, hc⟩ := hb
    set w := b.1.2.log
    have hfit := hp.2 _ .first
    have hcom : b.1.1.origin.com = c₀ := hfit.1
    have hnt := hn _ .first
    -- fewer than T parties took part or are corrupt
    have hlt : #(X b.1) + #C < c₀.T := by
      have hsub : (X b.1 ∪ C).image (S.card w.pub) ⊆ {c ∈ b.1.1.origin.com.parties |
          (∃ r : Request τ, (r.share = b.1.1.origin ∧ r.msg = b.1.1.msg) ∧ d w c r) ∨ ¬ M.Honest w b.1.1.origin c} := by
        intro c hcm
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hcm
        rw [mem_filter, hcom, ← him w.pub]
        refine ⟨mem_image_of_mem _ (mem_univ i), ?_⟩
        rcases mem_union.1 hi with hi | hi
        · exact .inl (mem_filter.1 hi).2.2
        · exact .inr fun hh => hh.2 ⟨i, rfl, (hc i).2 hi, fun h => hm h.1⟩
      have hdis : Disjoint (X b.1) C := disjoint_left.2 fun i hi hiC => (mem_filter.1 hi).2.1 hiC
      have := card_le_card hsub
      rw [card_image_of_injective _ (hinj _), card_union_of_disjoint hdis] at this
      have hne : ¬ c₀.T ≤ #{c ∈ b.1.1.origin.com.parties | (∃ r : Request τ, (r.share = b.1.1.origin ∧ r.msg = b.1.1.msg) ∧
          d w c r) ∨ ¬ M.Honest w b.1.1.origin c} := by rw [← hcom]; exact hnt
      omega
    have huniv : c₀.T ≤ #(univ : Finset τ.Id) := by
      rw [← card_image_of_injective univ (hinj w.pub), him]; exact hT
    have hrest : #(univ : Finset τ.Id) ≤ #(univ.filter (· ∉ C)) + #C := by
      refine le_trans (card_le_card fun i _ => ?_) (card_union_le _ _)
      by_cases h : i ∈ C
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
    obtain ⟨D, hXD, hD1, hD2⟩ := exists_subsuperset_card_eq (s := X b.1) (t := univ.filter (· ∉ C))
      (n := c₀.T - 1 - #C) (fun i hi => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hi).2.1⟩) (by omega) (by omega)
    exact ⟨D, mem_powersetCard.2 ⟨hD1, hD2⟩, hF', hb', hXD⟩
  · refine Finset.sum_le_sum fun D hD' => ?_
    rw [hgood]
    refine Prog.Le.pr E (simulate M M false Model.noResharing C (C ∪ D) subset_union_left (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ => Iff.rfl) (fun _ _ => by simp [M, Model.fixed]) (fun h => by cases h) A _ _ ?_ ?_)
    · intro f' ga k gs ht hdv
      have hD1 := (mem_powersetCard.1 hD').2
      simp only [Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left, ht.pub]
      refine Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨hv, hp⟩, hn⟩, ⟨hk, hu, hc⟩, hX⟩ => ?_
      have hcs : ∀ i, gs.log.Corrupt i ↔ i ∈ C ∪ D := ht.corrupt_s hdv
      have hus : gs.log.Unmoved := fun i run h new aux hs => hu i run h new aux ((ht.started_s i run _).1 hs).2
      have hcom : f'.origin.com = c₀ := (hp.2 _ .first).1
      have h0 : strictAt 0 = false := rfl
      refine ⟨⟨hv, ?_, ?_⟩, ?_⟩
      · rcases hp.1 with hg | ⟨c, -, i, -, run, aux, -, hnk⟩
        · exact .inl (ht.pub ▸ hg)
        · exact absurd hnk (hk i run _)
      · intro h hr
        rw [h0] at hr
        rw [hus.reach hr]
        refine ⟨hcom, ?_⟩
        have hsub : {c ∈ f'.origin.com.parties | ¬ M.Honest gs.log f'.origin c} ⊆ (C ∪ D).image (S.card gs.log.pub) := by
          intro c hcm
          obtain ⟨hcp, hnh⟩ := mem_filter.1 hcm
          rw [hcom, ← him gs.log.pub] at hcp
          obtain ⟨i, -, rfl⟩ := mem_image.1 hcp
          by_contra hni
          refine hnh ⟨⟨i, rfl, trivial⟩, fun ⟨j, hj, hcj, _⟩ => hni (mem_image.2 ⟨j, (hcs j).1 hcj, hj⟩)⟩
        have h1 := (card_le_card hsub).trans card_image_le
        have h2 := card_union_le C D
        omega
      · intro h hl
        rw [hus.line hl]
        rintro ⟨r, hr, c, -, hdr⟩
        obtain ⟨i, hi, hiG, hda⟩ := hd D ga gs k ht hdv c r hdr
        have hiC : i ∉ C := fun h => hiG (mem_union_left _ h)
        have hiD : i ∉ D := fun h => hiG (mem_union_right _ h)
        refine hiD (hX (mem_filter.2 ⟨mem_univ _, hiC, r, hr, ?_⟩))
        rw [← ht.pub, hi]; exact hda
    · intro f' ga hdv
      refine Prog.Never.bind (Leaves.of_forall (fun ok => Prog.Never.ret fun ⟨_, ⟨_, _, hc⟩, _⟩ => ?_) _)
      obtain ⟨i, hi, h⟩ := hdv; exact hi (mem_union_left _ ((hc i).1 h))
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function

theorem Proof.levelUp : LevelUp := by
  intro τ O RO S _ _ c₀ E C A hD hinj him hC hT
  refine ⟨?_, ?_⟩
  · exact levelUp_forged c₀ E C A hD hinj him hC hT (fun w => w.Approved) false
      fun D ga gs k ht hdv c r ⟨i, hi, run, hs⟩ => by
        obtain ⟨hiG, hs'⟩ := (ht.started_s i run _).1 hs
        exact ⟨i, hi, hiG, i, ht.pub ▸ hi, run, hs'⟩
  · exact levelUp_forged c₀ E C A hD hinj him hC hT (fun w => w.Answered) true
      fun D ga gs k ht hdv c r ⟨y, i, hi, run, hs, hn⟩ => by
        obtain ⟨hiG, hs'⟩ := (ht.started_s i run _).1 hs
        exact ⟨i, hi, hiG, y, i, ht.pub ▸ hi, run, hs', ((ht.noted_s i run _).1 hn).2⟩
end Common.Threshold
