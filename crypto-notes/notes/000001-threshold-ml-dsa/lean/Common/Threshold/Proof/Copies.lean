import Common.Threshold.Statement.Copies
import Common.Threshold.Proof.Guess
/-! # Proof that independent copies compose

Two steps. The set-ups draw their values without calls, so the reduction may draw the other copies' set-ups after the
real one, which has the same law. Then the reduction, which runs the other copies and passes the moves of its own copy
on, plays the copies game move by move, and a forgery under a key of its copy is a forgery against that copy. -/
noncomputable section
namespace Common
open Classical Function

/-! ## Draws in another order -/
theorem PMF.bind_eq' {β γ : Type} (p : PMF β) (f : β → PMF γ) : (p >>= f) = p.bind f := rfl
theorem PMF.pure_eq' {β : Type} (a : β) : (pure a : PMF β) = PMF.pure a := rfl
/-- Replacing one of `n` independent draws by a fresh draw of the same law changes nothing. -/
theorem PMF.each_update {β γ : Type} (D : PMF β) : ∀ (n : ℕ) (j : Fin n) (K : (Fin n → β) → PMF γ),
    (each n fun _ => D).bind K = D.bind fun x => (each n fun _ => D).bind fun r => K (update r j x)
  | 0, j, _ => j.elim0
  | n + 1, j, K => by
    simp only [each, PMF.bind_eq', PMF.pure_eq', PMF.bind_bind, PMF.pure_bind]
    refine Fin.cases ?_ (fun j' => ?_) j
    · refine Eq.symm ((congrArg D.bind (funext fun x => ?_)))
      simp only [Fin.update_cons_zero]
      exact PMF.bind_const D _
    · simp only [← Fin.cons_update]
      rw [PMF.bind_comm D D]
      refine congrArg D.bind (funext fun a => ?_)
      exact PMF.each_update D n j' fun v => K (Fin.cons a v)
end Common

namespace Common
open Classical Function
variable {Q Q' Q'' α β γ σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}

/-- The law of a program that makes no call, which no host changes. -/
def Prog.law0 : (p : Prog Q R α) → p.Calls (fun _ => true) 0 → PMF α
  | .ret a, _ => PMF.pure a
  | .draw d k, h => d.bind fun b => (k b).law0 (h b)
  | .ask _ _, h => absurd h.1 (by simp)
theorem Prog.lawWith_law0 (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Q R α) (hp : p.Calls (fun _ => true) 0)
    (K : α → Prog Q R β) (s : σ) : lawWith h (p.bind K) s = (p.law0 hp).bind fun a => lawWith h (K a) s := by
  induction p with
  | ret a => simp only [Prog.bind, Prog.law0, PMF.pure_bind]
  | draw d f ih => simp only [Prog.bind, lawWith, Prog.law0, ih _ (hp _), PMF.bind_bind]
  | ask x f ih => exact absurd hp.1 (by simp)
/-- Passed through hosts, a program that makes no call keeps its law. -/
theorem Prog.lawWith_via_serve_law0 (g : (x : Q) → Prog Q' R' (R x)) (h' : (x : Q') → σ' → Prog Q'' R'' (R' x × σ'))
    (h : (x : Q'') → σ → PMF (R'' x × σ)) (p : Prog Q R α) (hp : p.Calls (fun _ => true) 0) (t : σ')
    (K : α × σ' → Prog Q'' R'' β) (s : σ) :
    lawWith h (((p.via g).serve h' t).bind K) s = (p.law0 hp).bind fun a => lawWith h (K (a, t)) s := by
  induction p with
  | ret a => simp only [Prog.via, Prog.serve, Prog.bind, Prog.law0, PMF.pure_bind]
  | draw d f ih => simp only [Prog.via, Prog.serve, Prog.bind, lawWith, Prog.law0, ih _ (hp _), PMF.bind_bind]
  | ask x f ih => exact absurd hp.1 (by simp)
theorem Prog.calls_each (s : Prog Q R α) (hs : s.Calls (fun _ => true) 0) :
    ∀ n, (each n fun _ => s).Calls (fun _ => true) 0 := by
  have bind0 : ∀ {γ δ : Type} (p : Prog Q R γ) (k : γ → Prog Q R δ), p.Calls (fun _ => true) 0 →
      (∀ a, (k a).Calls (fun _ => true) 0) → (p.bind k).Calls (fun _ => true) 0 := by
    intro γ δ p k hp hk
    induction p with
    | ret a => exact hk a
    | draw d f ih => exact fun b => ih b (hp b)
    | ask x f ih => exact absurd hp.1 (by simp)
  intro n
  induction n with
  | zero => trivial
  | succ n ih => exact bind0 _ _ hs fun a => bind0 _ _ ih fun v => trivial
theorem Prog.law0_each (s : Prog Q R α) (hs : s.Calls (fun _ => true) 0) (h : (x : Q) → σ → PMF (R x × σ)) :
    ∀ n (K : (Fin n → α) → Prog Q R β) (t : σ), lawWith h ((each n fun _ => s).bind K) t =
      (each n fun _ => s.law0 hs).bind fun v => lawWith h (K v) t
  | 0, K, t => by simp only [each, Prog.pure_eq, Prog.bind_ret_left, PMF.pure_eq', PMF.pure_bind]
  | n + 1, K, t => by
    simp only [each, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left, PMF.bind_eq', PMF.pure_eq',
      PMF.bind_bind, PMF.pure_bind]
    rw [Prog.lawWith_law0 h s hs]
    exact congrArg _ (funext fun a => Prog.law0_each s hs h n (fun v => K (Fin.cons a v)) t)
end Common

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} (S : Scheme τ O RO)

/-- The calls of a machine of copy `j` reach its own copy's resources, and the other copies' stay as they are. -/
theorem serve_route {β : Type} (bad : Fin n × τ.Id → Prop) (y : Fin n × τ.Id) (q : Prog (O ⊕ S.Ask) (Two RO S.Ans) β)
    (z : Fin n → S.Shared) : (q.via (S.route y.1)).serve ((S.copies n).link bad y) z =
      (fun r => (r.1, update z y.1 r.2)) <$> q.serve (S.link (fun i => bad (y.1, i)) y.2) (z y.1) := by
  induction q generalizing z with
  | ret a => simp only [Prog.via, Prog.serve, Prog.map_eq, Prog.bind, update_eq_self]
  | draw d f ih => simp only [Prog.via, Prog.serve, ih]; rfl
  | ask x f ih =>
    rcases x with o | a
    · simp only [Prog.via, Prog.serve, Scheme.route, Scheme.link, call, Prog.bind, Prog.map_eq, ih]
    · simp only [Prog.via, Prog.serve, Scheme.route, Scheme.link, call, Prog.bind, Prog.map_eq,
        Prog.bind_assoc, Option.bind_some, if_true]
      refine congrArg _ (funext fun r => ?_)
      refine (ih r.1 (update z y.1 r.2)).trans ?_
      simp only [update_idem, update_self, Prog.map_eq]
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} (S : Scheme τ O RO)

/-- A program on the oracles, passed through the game of the single copy, is the same program there. -/
theorem serve_oracles (M : Model S) {β : Type} (q : Prog O RO β) (g : Config S) :
    (q.via fun o => call (R := Move.Reply) (Move.oracle o)).serve M.answer g = (fun a => (a, g)) <$> q := by
  induction q with
  | ret a => rfl
  | draw d f ih => simp only [Prog.via, Prog.serve, ih]; rfl
  | ask x f ih =>
    show ((call (R := Move.Reply) (Move.oracle x)).bind _).serve M.answer g = _
    rw [Prog.serve_bind]
    show ((call x).bind fun v => Prog.ret (v, g)).bind _ = (fun a => (a, g)) <$> ((call x).bind f)
    rw [Prog.map_bind', Prog.bind_assoc]
    exact congrArg _ (funext fun v => ih v)

theorem answer_oracle (M : Model S) (o : O) (g : Config S) : M.answer (.oracle o) g = (·, g) <$> call o := rfl
/-- The host by which the reduction runs a machine of another copy. -/
def asideHost (k : Others S n) (x : Fin n × τ.Id) : (a : O ⊕ S.Ask) → S.Shared → Prog (Move S) Move.Reply (Two RO S.Ans a × S.Shared)
  | .inl o, z => (·, z) <$> call (R := Move.Reply) (Move.oracle o)
  | .inr a, z => (S.ideal (fun i => k.bad (x.1, i)) (some x.2) a z).via fun o => call (R := Move.Reply) (Move.oracle o)
theorem serve_aside (M : Model S) (k : Others S n) (x : Fin n × τ.Id) {β : Type} (q : Prog (O ⊕ S.Ask) (Two RO S.Ans) β)
    (z : S.Shared) (g : Config S) : (q.serve (asideHost S k x) z).serve M.answer g =
      (fun r => (r, g)) <$> q.serve (S.link (fun i => k.bad (x.1, i)) x.2) z := by
  induction q generalizing z with
  | ret a => rfl
  | draw d f ih => simp only [Prog.serve, ih]; rfl
  | ask a f ih =>
    rcases a with o | a
    · show (((call (R := Move.Reply) (Move.oracle o)).bind fun v => Prog.ret (v, z)).bind _).serve M.answer g = _
      rw [Prog.serve_bind, Prog.serve_bind, serve_call, answer_oracle]
      simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
      refine congrArg _ (funext fun v => ?_)
      exact (ih v z).trans rfl
    · show (((S.ideal _ (some x.2) a z).via _).bind _).serve M.answer g = _
      rw [Prog.serve_bind, serve_oracles]
      simp only [Prog.map_eq, Prog.bind_assoc, Prog.bind_ret_left]
      show _ = ((S.ideal (fun i => k.bad (x.1, i)) (some x.2) a z).bind fun r =>
        (f r.1).serve (S.link (fun i => k.bad (x.1, i)) x.2) r.2).bind fun a => Prog.ret (a, g)
      rw [Prog.bind_assoc]
      exact congrArg _ (funext fun (r : S.Ans a × S.Shared) => (ih r.1 r.2).trans rfl)
end Common.Threshold

/-! ## The relation between the copies game and the reduction's game -/
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} (S : Scheme τ O RO)

/-- How the reduction for copy `j` follows the copies game. It holds the other copies, the single game holds copy `j`,
and the single log shows copy `j`'s steps with their commands and notes read for copy `j`. -/
structure Mirror (j : Fin n) (C : Finset (Fin n × τ.Id)) (gc : Config (S.copies n)) (k : Others S n) (gs : Config S) :
    Prop where
  pub : k.pub = gc.log.pub
  pubj : gs.log.pub = gc.log.pub j
  state : ∀ y : Fin n × τ.Id, y.1 ≠ j → k.state y = gc.state y
  statej : ∀ i, gs.state i = gc.state (j, i)
  shared : ∀ j', j' ≠ j → k.shared j' = gc.shared j'
  sharedj : gs.shared = gc.shared j
  bad : ∀ y, k.bad y ↔ y ∈ C
  corrupt : ∀ y, gc.log.Corrupt y ↔ y ∈ C
  corruptj : ∀ i, gs.log.Corrupt i ↔ (j, i) ∈ C
  begun : ∀ y run, (y, run) ∈ k.begun ↔ ∃ t, gc.log.Started y run t
  started : ∀ i run t', gs.log.Started i run t' ↔ ∃ t, Command.part j t = some t' ∧ gc.log.Started (j, i) run t
  noted : ∀ i run z, gs.log.Noted i run z ↔ gc.log.Noted (j, i) run (Note.tag j z)
  within : ∀ y run t, gc.log.Started y run t → (Command.part y.1 t).isSome
  tagged : ∀ y run z, gc.log.Noted y run z → ∃ z', z = Note.tag y.1 z'

/-- The reduction and the single game below it, as one host. -/
def copyJoint (M : Model S) (j : Fin n) (x : Move (S.copies n)) (s : Others S n × Config S) :
    Prog O RO (x.Reply × Others S n × Config S) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (copyHost S j x s.1).serve M.answer s.2

/-- The relation that a joint answer keeps. -/
def Follows (j : Fin n) (C : Finset (Fin n × τ.Id)) {ρ : Type} (r : (ρ × Config (S.copies n)) × (ρ × Others S n × Config S)) :
    Prop := r.1.1 = r.2.1 ∧ Mirror S j C r.1.2 r.2.2.1 r.2.2.2

variable {S} (f : Committee τ → ℕ) (M : Model S) (j : Fin n) (C : Finset (Fin n × τ.Id))
theorem mirror_oracle (o : O) (gc : Config (S.copies n)) (k : Others S n) (gs : Config S) (hm : Mirror S j C gc k gs) :
    ∃ P : Prog O RO ((RO o × Config (S.copies n)) × (RO o × Others S n × Config S)),
      (Model.ofCopies S f).answer (.oracle o) gc = Prod.fst <$> P ∧ copyJoint S M j (.oracle o) (k, gs) = Prod.snd <$> P ∧
      Leaves (Follows S j C) P :=
  ⟨(fun v => ((v, gc), (v, k, gs))) <$> call o, rfl, rfl, fun _ => ⟨rfl, hm⟩⟩
theorem mirror_corrupt (y : Fin n × τ.Id) (gc : Config (S.copies n)) (k : Others S n) (gs : Config S)
    (hm : Mirror S j C gc k gs) :
    ∃ P : Prog O RO ((Option (S.copies n).State × Config (S.copies n)) × (Option (S.copies n).State × Others S n × Config S)),
      (Model.ofCopies S f).answer (.corrupt y) gc = Prod.fst <$> P ∧ copyJoint S M j (.corrupt y) (k, gs) = Prod.snd <$> P ∧
      Leaves (Follows S j C) P := by
  refine ⟨.ret ((none, gc), (none, k, gs)), ?_, rfl, ⟨rfl, hm⟩⟩
  simp only [Model.answer, Model.ofCopies, Model.static, false_and, if_false]; rfl
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} {S : Scheme τ O RO}
  (f : Committee τ → ℕ) (M : Model S) (j : Fin n) (C : Finset (Fin n × τ.Id))

/-- Two programs that read one program in two ways are the parts of a joint program. -/
theorem joint_of {β A B : Type} (q : Prog O RO β) (u : β → A) (v : β → B) {K : A × B → Prop} (hK : ∀ b, K (u b, v b))
    {p₁ : Prog O RO A} {p₂ : Prog O RO B} (h₁ : p₁ = q.bind fun b => .ret (u b)) (h₂ : p₂ = q.bind fun b => .ret (v b)) :
    ∃ P : Prog O RO (A × B), p₁ = Prod.fst <$> P ∧ p₂ = Prod.snd <$> P ∧ Leaves K P :=
  ⟨q.bind fun b => .ret (u b, v b), by rw [h₁, Prog.map_bind']; rfl, by rw [h₂, Prog.map_bind']; rfl,
    Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun b _ => hK b⟩
theorem cj_ideal_own (c : Option (Fin n × τ.Id)) (a : Fin n × S.Ask) (k : Others S n) (gs : Config S)
    (hb : ∀ x ∈ c, k.bad x) (ha : a.1 = j) (hs : ∀ i ∈ c.bind (fun x => if x.1 = j then some x.2 else none), gs.log.Corrupt i) :
    copyJoint S M j (.ideal c a) (k, gs) = (S.ideal gs.log.Corrupt (c.bind fun x => if x.1 = j then some x.2 else none) a.2
      gs.shared).bind fun r => .ret (some r.1, k, { gs with shared := r.2 }) := by
  simp only [copyJoint, copyHost, if_pos hb, if_pos ha, Prog.bind_eq, Prog.serve_bind, serve_call]
  simp only [Model.answer, if_pos hs, Prog.map_eq, Prog.bind_assoc]
  rfl
theorem cj_ideal_aside (c : Option (Fin n × τ.Id)) (a : Fin n × S.Ask) (k : Others S n) (gs : Config S)
    (hb : ∀ x ∈ c, k.bad x) (ha : ¬ a.1 = j) : copyJoint S M j (.ideal c a) (k, gs) =
      (S.ideal (fun i => k.bad (a.1, i)) (c.bind fun x => if x.1 = a.1 then some x.2 else none) a.2 (k.shared a.1)).bind
        fun r => .ret (some r.1, { k with shared := update k.shared a.1 r.2 }, gs) := by
  simp only [copyJoint, copyHost, if_pos hb, if_neg ha]
  rw [serve_map, serve_oracles]
  simp only [Prog.map_eq, Prog.bind_assoc]
  rfl
theorem answer_ideal_copies (c : Option (Fin n × τ.Id)) (a : Fin n × S.Ask) (gc : Config (S.copies n))
    (hc : ∀ x ∈ c, gc.log.Corrupt x) : (Model.ofCopies S f).answer (.ideal c a) gc =
      (S.ideal (fun i => gc.log.Corrupt (a.1, i)) (c.bind fun x => if x.1 = a.1 then some x.2 else none) a.2
        (gc.shared a.1)).bind fun r => .ret (some r.1, { gc with shared := update gc.shared a.1 r.2 }) := by
  simp only [Model.answer, if_pos hc]
  show ((S.ideal (fun i => gc.log.Corrupt (a.1, i)) _ a.2 (gc.shared a.1)).bind fun r =>
    Prog.ret (r.1, update gc.shared a.1 r.2)).bind (fun r => Prog.ret (some r.1, { gc with shared := r.2 })) = _
  rw [Prog.bind_assoc]; rfl
theorem mirror_ideal (c : Option (Fin n × τ.Id)) (a : Fin n × S.Ask) (gc : Config (S.copies n)) (k : Others S n)
    (gs : Config S) (hm : Mirror S j C gc k gs) :
    ∃ P : Prog O RO ((Option (S.Ans a.2) × Config (S.copies n)) × (Option (S.Ans a.2) × Others S n × Config S)),
      (Model.ofCopies S f).answer (.ideal c a) gc = Prod.fst <$> P ∧ copyJoint S M j (.ideal c a) (k, gs) = Prod.snd <$> P ∧
      Leaves (Follows S j C) P := by
  by_cases hc : ∀ x ∈ c, x ∈ C
  · have hca : ∀ x ∈ c, gc.log.Corrupt x := fun x hx => (hm.corrupt x).2 (hc x hx)
    have hcb : ∀ x ∈ c, k.bad x := fun x hx => (hm.bad x).2 (hc x hx)
    rw [answer_ideal_copies f c a gc hca]
    by_cases ha : a.1 = j
    · obtain ⟨j', a⟩ := a
      subst ha
      have hcs : ∀ i ∈ c.bind (fun x => if x.1 = j' then some x.2 else none), gs.log.Corrupt i := by
        intro i hi
        obtain ⟨x, hx, hi⟩ := Option.mem_bind_iff.1 hi
        by_cases e : x.1 = j'
        · simp only [e, if_true, Option.mem_def, Option.some.injEq] at hi
          exact (hm.corruptj _).2 (by rw [← hi, ← e]; exact hc x hx)
        · simp [e] at hi
      have hbad : (fun i => gc.log.Corrupt (j', i)) = gs.log.Corrupt :=
        funext fun i => propext ((hm.corrupt _).trans (hm.corruptj i).symm)
      rw [cj_ideal_own M j' c (j', a) k gs hcb rfl hcs, hm.sharedj, ← hbad]
      refine joint_of _ _ _ (fun r => ⟨rfl, ?_⟩) rfl rfl
      exact { hm with
        shared := fun j'' hj => (hm.shared j'' hj).trans (update_of_ne hj _ _).symm
        sharedj := (update_self j' r.2 gc.shared).symm }
    · have hbad : (fun i => k.bad (a.1, i)) = fun i => gc.log.Corrupt (a.1, i) :=
        funext fun i => propext ((hm.bad _).trans (hm.corrupt _).symm)
      rw [cj_ideal_aside M j c a k gs hcb ha, hbad, hm.shared a.1 ha]
      refine joint_of _ _ _ (fun r => ⟨rfl, ?_⟩) rfl rfl
      exact { hm with
        shared := fun j' hj => by
          show update k.shared a.1 r.2 j' = update gc.shared a.1 r.2 j'
          by_cases e : j' = a.1
          · subst e; rw [update_self, update_self]
          · rw [update_of_ne e, update_of_ne e]; exact hm.shared j' hj
        sharedj := hm.sharedj.trans (update_of_ne (Ne.symm ha) _ _).symm }
  · have hca : ¬ ∀ x ∈ c, gc.log.Corrupt x := fun h => hc fun x hx => (hm.corrupt x).1 (h x hx)
    have hcb : ¬ ∀ x ∈ c, k.bad x := fun h => hc fun x hx => (hm.bad x).1 (h x hx)
    refine ⟨.ret ((none, gc), (none, k, gs)), ?_, ?_, ⟨rfl, hm⟩⟩
    · simp only [Model.answer, if_neg hca]; rfl
    · simp only [copyJoint, copyHost, if_neg hcb]; rfl

/-! ## One step of a machine, in the three places where it may run -/
/-- One step of machine `i` from the state `s`, on the oracles and the resources `z` of its copy. -/
def runM (S : Scheme τ O RO) (bad : τ.Id → Prop) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (s : S.State) (z : S.Shared) :
    Prog O RO (((S.Out × List (Note τ)) × S.State) × S.Shared) :=
  (sample S.coins).bind fun c => (S.step i run x c s).serve (S.link bad i) z
/-- The state of the game after a step with the reply `o`, the new state `s` and the new resources `z`. -/
def Config.next (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (o : S.Out × List (Note τ)) (s : S.State)
    (z : S.Shared) : Config S := ⟨g.log.add (.step i run x o.1 o.2), update g.state i s, z⟩
section Next
variable (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (o : S.Out × List (Note τ)) (s : S.State) (z : S.Shared)
theorem Config.next_self : (g.next i run x o s z).state i = s := by simp [Config.next]
theorem Config.next_ne {i' : τ.Id} (h : i' ≠ i) : (g.next i run x o s z).state i' = g.state i' := update_of_ne h _ _
theorem Config.next_corrupt (i' : τ.Id) : (g.next i run x o s z).log.Corrupt i' ↔ g.log.Corrupt i' := by
  simp [Config.next, Log.Corrupt, Log.add]
theorem Config.next_started (i' : τ.Id) (run' : ℕ) (t : Command τ) :
    (g.next i run x o s z).log.Started i' run' t ↔ (i' = i ∧ run' = run ∧ x = .inl t) ∨ g.log.Started i' run' t :=
  Config.started_after g i run x (o, s) i' run' t
theorem Config.next_noted (i' : τ.Id) (run' : ℕ) (y : Note τ) :
    (g.next i run x o s z).log.Noted i' run' y ↔ (i' = i ∧ run' = run ∧ y ∈ o.2) ∨ g.log.Noted i' run' y := by
  simp only [Config.next, Log.Noted, Log.add, List.mem_cons, Event.step.injEq]
  constructor
  · rintro ⟨x', o', l, ⟨rfl, rfl, -, -, rfl⟩ | h, hy⟩
    · exact .inl ⟨rfl, rfl, hy⟩
    · exact .inr ⟨x', o', l, h, hy⟩
  · rintro (⟨rfl, rfl, hy⟩ | ⟨x', o', l, h, hy⟩)
    · exact ⟨_, _, _, .inl ⟨rfl, rfl, rfl, rfl, rfl⟩, hy⟩
    · exact ⟨x', o', l, .inr h, hy⟩
end Next
theorem answer_step_ok (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (g : Config S)
    (hc : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) :
    M.answer (.step i run x) g = (runM S g.log.Corrupt i run x (g.state i) g.shared).bind fun r =>
      .ret (some r.1.1, g.next i run x r.1.1 r.1.2 r.2) := by
  simp only [Model.answer, if_pos hc]; rfl
/-- The command or message as copy `j` reads it. -/
def reads (S : Scheme τ O RO) (j : Fin n) : Command (τ.copies n) ⊕ S.In → Option (Command τ ⊕ S.In)
  | .inl t => (t.part j).map .inl
  | .inr m => some (.inr m)
theorem copies_step (y : Fin n × τ.Id) (run : ℕ) {x : Command (τ.copies n) ⊕ S.In} {x' : Command τ ⊕ S.In}
    (hx : reads S y.1 x = some x') (c : S.Coins) (s : S.State) : (S.copies n).step y run x c s =
      (fun r => ((some r.1.1, r.1.2.map (Note.tag y.1)), r.2)) <$> (S.step y.2 run x' c s).via (S.route y.1) := by
  rcases x with t | m
  · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.1 hx
    show (t.part y.1).elim _ _ = _
    rw [ht]; rfl
  · cases hx; rfl
theorem answer_step_copies (y : Fin n × τ.Id) (run : ℕ) {x : Command (τ.copies n) ⊕ S.In} {x' : Command τ ⊕ S.In}
    (hx : reads S y.1 x = some x') (gc : Config (S.copies n))
    (hc : ¬ gc.log.Corrupt y ∧ (Model.ofCopies S f).allows gc.log y run x ∧ (x.isLeft → ∀ t, ¬ gc.log.Started y run t)) :
    (Model.ofCopies S f).answer (.step y run x) gc =
      (runM S (fun i => gc.log.Corrupt (y.1, i)) y.2 run x' (gc.state y) (gc.shared y.1)).bind fun r =>
        .ret (some (some r.1.1.1, r.1.1.2.map (Note.tag y.1)),
          gc.next y run x (some r.1.1.1, r.1.1.2.map (Note.tag y.1)) r.1.2 (update gc.shared y.1 r.2)) := by
  refine (answer_step_ok (Model.ofCopies S f) y run x gc hc).trans ?_
  refine congrArg (Prog.draw S.coins) (funext fun c => ?_)
  show (((S.copies n).step y run x c (gc.state y)).serve _ gc.shared).bind _ =
    ((S.step y.2 run x' c (gc.state y)).serve _ (gc.shared y.1)).bind _
  have e : ((S.copies n).step y run x c (gc.state y)).serve ((S.copies n).link gc.log.Corrupt y) gc.shared =
      (fun r => (((some r.1.1.1, r.1.1.2.map (Note.tag y.1)), r.1.2), update gc.shared y.1 r.2)) <$>
        (S.step y.2 run x' c (gc.state y)).serve (S.link (fun i => gc.log.Corrupt (y.1, i)) y.2) (gc.shared y.1) := by
    refine (congrArg (Prog.serve _ · gc.shared) (copies_step y run hx c (gc.state y))).trans ?_
    refine (serve_map _ _ _ _).trans ((congrArg _ (serve_route S _ y _ _)).trans ?_)
    exact Prog.bind_map' _ _ _
  rw [e, Prog.bind_map']
theorem serve_stepAside (y : Fin n × τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (k : Others S n) (gs : Config S) :
    (S.stepAside y run x k).serve M.answer gs =
      (runM S (fun i => k.bad (y.1, i)) y.2 run x (k.state y) (k.shared y.1)).bind fun r =>
        .ret ((r.1.1, { k with state := update k.state y r.1.2, shared := update k.shared y.1 r.2 }), gs) := by
  refine congrArg (Prog.draw S.coins) (funext fun c => ?_)
  show (((S.step y.2 run x c (k.state y)).serve (asideHost S k y) (k.shared y.1)).bind _).serve M.answer gs =
    ((S.step y.2 run x c (k.state y)).serve _ (k.shared y.1)).bind _
  rw [Prog.serve_bind, serve_aside, Prog.bind_map']
  rfl
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} {S : Scheme τ O RO}
  (f : Committee τ → ℕ) (M : Model S) (j : Fin n) (C : Finset (Fin n × τ.Id))

/-- The reduction's record after a run has begun, if `c` holds. -/
def Others.begin (k : Others S n) (c : Bool) (y : Fin n × τ.Id) (run : ℕ) : Others S n :=
  if c then { k with begun := (y, run) :: k.begun } else k
variable (y : Fin n × τ.Id) (run : ℕ) (x : Command (τ.copies n) ⊕ S.In) (k : Others S n) (gs : Config S)
theorem cj_step_stop (h : k.bad y ∨ (x.isLeft ∧ (y, run) ∈ k.begun)) :
    copyJoint S M j (.step y run x) (k, gs) = .ret (none, k, gs) := by
  simp only [copyJoint, copyHost, if_pos h]; rfl
theorem cj_step_mixed (hx : reads S y.1 x = none) : copyJoint S M j (.step y run x) (k, gs) = .ret (none, k, gs) := by
  by_cases h : k.bad y ∨ (x.isLeft ∧ (y, run) ∈ k.begun)
  · exact cj_step_stop M j y run x k gs h
  rcases x with t | m
  · have ht : t.part y.1 = none := by simpa [reads] using hx
    simp only [copyJoint, copyHost, if_neg h, Sum.getLeft?, Option.map_some, ht]; rfl
  · cases hx
theorem cj_step_own (h : ¬ (k.bad y ∨ (x.isLeft ∧ (y, run) ∈ k.begun))) (hy : y.1 = j) {x' : Command τ ⊕ S.In}
    (hx : reads S y.1 x = some x') : copyJoint S M j (.step y run x) (k, gs) = (M.answer (.step y.2 run x') gs).bind
      fun r => .ret (r.1.map fun o => (some o.1, o.2.map (Note.tag y.1)), k.begin (x.isLeft && r.1.isSome) y run, r.2) := by
  subst hy
  rcases x with t | m
  · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.1 hx
    simp only [copyJoint, copyHost, if_neg h, Sum.getLeft?, Option.map_some, ht, if_true]
    rw [serve_map, serve_call]
    exact Prog.bind_map' _ _ _
  · cases hx
    simp only [copyJoint, copyHost, if_neg h, if_true]
    rw [serve_map, serve_call]
    exact Prog.bind_map' _ _ _
theorem cj_step_aside (h : ¬ (k.bad y ∨ (x.isLeft ∧ (y, run) ∈ k.begun))) (hy : ¬ y.1 = j) {x' : Command τ ⊕ S.In}
    (hx : reads S y.1 x = some x') : copyJoint S M j (.step y run x) (k, gs) =
      (runM S (fun i => k.bad (y.1, i)) y.2 run x' (k.state y) (k.shared y.1)).bind fun r =>
        .ret (some (some r.1.1.1, r.1.1.2.map (Note.tag y.1)), Others.begin
          { k with state := update k.state y r.1.2, shared := update k.shared y.1 r.2 } x.isLeft y run, gs) := by
  rcases x with t | m
  · obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.1 hx
    simp only [copyJoint, copyHost, if_neg h, Sum.getLeft?, Option.map_some, ht, if_neg hy]
    rw [serve_map, serve_stepAside, Prog.map_bind', Prog.map_bind']
    rfl
  · cases hx
    simp only [copyJoint, copyHost, if_neg h, if_neg hy]
    rw [serve_map, serve_stepAside, Prog.map_bind', Prog.map_bind']
    rfl
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} {S : Scheme τ O RO}

theorem Committee.tag_injective (j : Fin n) : Injective (Committee.tag (τ := τ) j) := by
  rintro ⟨T, P, l⟩ ⟨T', P', l'⟩ h
  simp only [Committee.tag, Committee.mk.injEq] at h
  obtain ⟨rfl, hP, rfl⟩ := h
  rw [image_injective (Prod.mk_right_injective j) hP]
theorem Note.tag_injective (j : Fin n) : Injective (Note.tag (τ := τ) j) := by
  intro a b h
  cases a <;> cases b <;> simp only [Note.tag, reduceCtorEq, Note.key.injEq, Note.token.injEq, Note.release.injEq,
    Note.signature.injEq, Note.blame.injEq, Note.erased.injEq, Prod.mk.injEq, true_and, Holding.mk.injEq] at h ⊢
  all_goals first | exact h | (rename_i h₁ h₂; cases h₁; cases h₂; exact by simpa using ⟨h.1, Committee.tag_injective j h.2⟩)
section Begin
variable (k : Others S n) (c : Bool) (y : Fin n × τ.Id) (run : ℕ)
theorem Others.begin_pub : (k.begin c y run).pub = k.pub := by cases c <;> rfl
theorem Others.begin_state : (k.begin c y run).state = k.state := by cases c <;> rfl
theorem Others.begin_shared : (k.begin c y run).shared = k.shared := by cases c <;> rfl
theorem Others.begin_bad : (k.begin c y run).bad = k.bad := by cases c <;> rfl
theorem Others.mem_begin (y' : Fin n × τ.Id) (run' : ℕ) :
    (y', run') ∈ (k.begin c y run).begun ↔ (c = true ∧ y' = y ∧ run' = run) ∨ (y', run') ∈ k.begun := by
  cases c <;> simp [Others.begin]
end Begin
theorem reads_inl {j : Fin n} {x : Command (τ.copies n) ⊕ S.In} {x' : Command τ ⊕ S.In} (hx : reads S j x = some x')
    (t' : Command τ) : x' = .inl t' ↔ ∃ t, Command.part j t = some t' ∧ x = .inl t := by
  rcases x with t | m
  · obtain ⟨t'', ht, rfl⟩ := Option.map_eq_some_iff.1 hx
    simp [ht]
  · cases hx; simp
theorem reads_within {j : Fin n} {t : Command (τ.copies n)} {x' : Command τ ⊕ S.In} (hx : reads S j (.inl t) = some x') :
    (t.part j).isSome := by
  obtain ⟨t'', ht, -⟩ := Option.map_eq_some_iff.1 hx
  simp [ht]

variable {j : Fin n} {C : Finset (Fin n × τ.Id)} {gc : Config (S.copies n)} {k : Others S n} {gs : Config S}
theorem Mirror.begun_next (hm : Mirror S j C gc k gs) (y : Fin n × τ.Id) (run : ℕ) (x : Command (τ.copies n) ⊕ S.In)
    (o : Option S.Out × List (Note (τ.copies n))) (s : S.State) (z : Fin n → S.Shared) {k' : Others S n}
    (hk : k'.begun = k.begun) (y' : Fin n × τ.Id) (run' : ℕ) :
    (y', run') ∈ (k'.begin x.isLeft y run).begun ↔ ∃ t, (gc.next y run x o s z).log.Started y' run' t := by
  simp only [Others.mem_begin, hk, hm.begun, Config.next_started, exists_or]
  rcases x with t | m <;> simp
theorem Mirror.within_next (hm : Mirror S j C gc k gs) (y : Fin n × τ.Id) (run : ℕ) {x : Command (τ.copies n) ⊕ S.In}
    {x' : Command τ ⊕ S.In} (hx : reads S y.1 x = some x') (o : Option S.Out × List (Note (τ.copies n))) (s : S.State)
    (z : Fin n → S.Shared) (y' : Fin n × τ.Id) (run' : ℕ) (t : Command (τ.copies n))
    (h : (gc.next y run x o s z).log.Started y' run' t) : (Command.part y'.1 t).isSome := by
  rcases (Config.next_started ..).1 h with ⟨rfl, rfl, rfl⟩ | h
  · exact reads_within hx
  · exact hm.within _ _ _ h
theorem Mirror.tagged_next (hm : Mirror S j C gc k gs) (y : Fin n × τ.Id) (run : ℕ) (x : Command (τ.copies n) ⊕ S.In)
    (o : S.Out × List (Note τ)) (s : S.State) (z : Fin n → S.Shared) (y' : Fin n × τ.Id) (run' : ℕ) (a : Note (τ.copies n))
    (h : (gc.next y run x (some o.1, o.2.map (Note.tag y.1)) s z).log.Noted y' run' a) : ∃ a', a = Note.tag y'.1 a' := by
  rcases (Config.next_noted ..).1 h with ⟨rfl, rfl, h'⟩ | h'
  · obtain ⟨a', -, rfl⟩ := List.mem_map.1 h'; exact ⟨a', rfl⟩
  · exact hm.tagged _ _ _ h'
/-- A step of a machine of copy `j`, which the single game runs. -/
theorem Mirror.own (hm : Mirror S j C gc k gs) (i : τ.Id) (run : ℕ) {x : Command (τ.copies n) ⊕ S.In}
    {x' : Command τ ⊕ S.In} (hx : reads S j x = some x') (o : S.Out × List (Note τ)) (s : S.State) (z : S.Shared) :
    Mirror S j C (gc.next (j, i) run x (some o.1, o.2.map (Note.tag j)) s (update gc.shared j z))
      (k.begin x.isLeft (j, i) run) (gs.next i run x' o s z) where
  pub := (k.begin_pub ..).trans hm.pub
  pubj := hm.pubj
  state y hy := by
    rw [Others.begin_state, Config.next_ne _ _ _ _ _ _ _ (fun e => hy (by rw [e]))]; exact hm.state y hy
  statej i' := by
    by_cases e : i' = i
    · subst e; rw [Config.next_self, Config.next_self]
    · rw [Config.next_ne _ _ _ _ _ _ _ e, Config.next_ne _ _ _ _ _ _ _ (fun e' => e (Prod.mk.inj e').2)]
      exact hm.statej i'
  shared j' hj := by rw [Others.begin_shared]; exact (hm.shared j' hj).trans (update_of_ne hj _ _).symm
  sharedj := (update_self j z gc.shared).symm
  bad y := by rw [Others.begin_bad]; exact hm.bad y
  corrupt y := (Config.next_corrupt ..).trans (hm.corrupt y)
  corruptj i' := (Config.next_corrupt ..).trans (hm.corruptj i')
  begun := hm.begun_next _ _ _ _ _ _ rfl
  started i' run' t' := by
    simp only [Config.next_started, hm.started, reads_inl hx, Prod.mk.injEq, true_and, and_or_left, exists_or]
    refine or_congr ⟨fun ⟨a, b, t, c, d⟩ => ⟨t, c, a, b, d⟩, fun ⟨t, c, a, b, d⟩ => ⟨a, b, t, c, d⟩⟩ Iff.rfl
  noted i' run' z' := by
    simp only [Config.next_noted, hm.noted, Prod.mk.injEq, true_and, List.mem_map_of_injective (Note.tag_injective j)]
  within := hm.within_next (j, i) run hx _ _ _
  tagged := hm.tagged_next (j, i) run x o s _
/-- A step of a machine of another copy, which the reduction runs. -/
theorem Mirror.aside (hm : Mirror S j C gc k gs) (y : Fin n × τ.Id) (hy : ¬ y.1 = j) (run : ℕ)
    {x : Command (τ.copies n) ⊕ S.In} {x' : Command τ ⊕ S.In} (hx : reads S y.1 x = some x')
    (o : S.Out × List (Note τ)) (s : S.State) (z : S.Shared) :
    Mirror S j C (gc.next y run x (some o.1, o.2.map (Note.tag y.1)) s (update gc.shared y.1 z))
      (Others.begin { k with state := update k.state y s, shared := update k.shared y.1 z } x.isLeft y run) gs where
  pub := (Others.begin_pub ..).trans hm.pub
  pubj := hm.pubj
  state y' hy' := by
    rw [Others.begin_state]
    by_cases e : y' = y
    · subst e; rw [Config.next_self]; exact update_self y' s k.state
    · rw [Config.next_ne _ _ _ _ _ _ _ e]; exact (update_of_ne e _ _).trans (hm.state y' hy')
  statej i := by rw [Config.next_ne _ _ _ _ _ _ _ (fun e => hy (by rw [← e]))]; exact hm.statej i
  shared j' hj := by
    rw [Others.begin_shared]
    show update k.shared y.1 z j' = update gc.shared y.1 z j'
    by_cases e : j' = y.1
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact hm.shared j' hj
  sharedj := hm.sharedj.trans (update_of_ne (Ne.symm hy) _ _).symm
  bad y' := by rw [Others.begin_bad]; exact hm.bad y'
  corrupt y' := (Config.next_corrupt ..).trans (hm.corrupt y')
  corruptj := hm.corruptj
  begun := hm.begun_next _ _ _ _ _ _ rfl
  started i run' t' := by
    have e : (j, i) ≠ y := fun e => hy (by rw [← e])
    simp only [Config.next_started, e, false_and, false_or]; exact hm.started i run' t'
  noted i run' z' := by
    have e : (j, i) ≠ y := fun e => hy (by rw [← e])
    simp only [Config.next_noted, e, false_and, false_or]; exact hm.noted i run' z'
  within := hm.within_next y run hx _ _ _
  tagged := hm.tagged_next y run x o s _

theorem mirror_step (f : Committee τ → ℕ) (y : Fin n × τ.Id) (run : ℕ) (x : Command (τ.copies n) ⊕ S.In)
    (hm : Mirror S j C gc k gs) :
    ∃ P : Prog O RO ((Option (Option S.Out × List (Note (τ.copies n))) × Config (S.copies n)) ×
        (Option (Option S.Out × List (Note (τ.copies n))) × Others S n × Config S)),
      (Model.ofCopies S f).answer (.step y run x) gc = Prod.fst <$> P ∧
      copyJoint S (.static f) j (.step y run x) (k, gs) = Prod.snd <$> P ∧ Leaves (Follows S j C) P := by
  by_cases h : k.bad y ∨ (x.isLeft ∧ (y, run) ∈ k.begun)
  · refine ⟨.ret ((none, gc), (none, k, gs)), answer_step_stop _ _ _ _ _ fun hc => ?_, cj_step_stop _ j y run x k gs h,
      ⟨rfl, hm⟩⟩
    rcases h with h | ⟨hl, h⟩
    · exact hc.1 ((hm.corrupt y).2 ((hm.bad y).1 h))
    · obtain ⟨t, ht⟩ := (hm.begun y run).1 h
      exact hc.2.2 hl t ht
  cases hx : reads S y.1 x with
  | none =>
    refine ⟨.ret ((none, gc), (none, k, gs)), answer_step_stop _ _ _ _ _ fun hc => ?_, cj_step_mixed _ j y run x k gs hx,
      ⟨rfl, hm⟩⟩
    rcases x with t | m
    · have := hc.2.1 t rfl
      simp [reads] at hx; simp [hx] at this
    · cases hx
  | some x' =>
    have hyC : y ∉ C := fun e => h (.inl ((hm.bad y).2 e))
    have hst : x.isLeft → ∀ t, ¬ gc.log.Started y run t := fun hl t ht => h (.inr ⟨hl, (hm.begun y run).2 ⟨t, ht⟩⟩)
    rw [answer_step_copies f y run hx gc ⟨fun e => hyC ((hm.corrupt y).1 e), fun t e => reads_within (e ▸ hx), hst⟩]
    by_cases hy : y.1 = j
    · obtain ⟨j', i⟩ := y
      subst hy
      have hbad : gs.log.Corrupt = fun i => gc.log.Corrupt (j', i) :=
        funext fun i => propext ((hm.corruptj i).trans (hm.corrupt _).symm)
      rw [cj_step_own _ j' (j', i) run x k gs h rfl hx, answer_step_ok (.static f) i run x' gs
        ⟨fun e => hyC ((hm.corruptj i).1 e), trivial, fun hl t' e => ?_⟩, Prog.bind_assoc, hbad, hm.statej, hm.sharedj]
      · refine joint_of _ _ _ (fun r => ⟨rfl, ?_⟩) rfl rfl
        have := hm.own i run hx r.1.1 r.1.2 r.2
        simpa only [Option.isSome_some, Bool.and_true] using this
      · obtain ⟨t, -, ht⟩ := (hm.started i run t').1 e
        rcases x with t₀ | m
        · exact hst rfl t ht
        · cases hx; cases hl
    · have hbad : (fun i => k.bad (y.1, i)) = fun i => gc.log.Corrupt (y.1, i) :=
        funext fun i => propext ((hm.bad _).trans (hm.corrupt _).symm)
      rw [cj_step_aside _ j y run x k gs h hy hx, hbad, hm.state y hy, hm.shared y.1 hy]
      exact joint_of _ _ _ (fun r => ⟨rfl, hm.aside y hy run hx r.1.1 r.1.2 r.2⟩) rfl rfl
end Common.Threshold

/-! ## A forgery under a key of copy `j` is a forgery against copy `j` -/
namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} {S : Scheme τ O RO} {j : Fin n}

def Holding.tag (j : Fin n) (h : Holding τ) : Holding (τ.copies n) := ⟨(j, h.key), h.com.tag j⟩
def Request.tag (j : Fin n) (r : Request τ) : Request (τ.copies n) := ⟨r.share.tag j, r.signers.image (j, ·), r.msg, r.aux⟩
def Command.tag (j : Fin n) : Command τ → Command (τ.copies n)
  | .keygen c aux => .keygen (c.tag j) aux
  | .reshare h c aux => .reshare (h.tag j) (c.tag j) aux
  | .sign r => .sign (r.tag j)
  | .coordinate r => .coordinate (r.tag j)
  | .other aux => .other aux
theorem mem_tagged {β : Type} [DecidableEq (Fin n × β)] {P : Finset β} {c : Fin n × β} :
    c ∈ P.image (j, ·) ↔ c.1 = j ∧ c.2 ∈ P := by
  simp only [mem_image]
  exact ⟨fun ⟨a, ha, e⟩ => e ▸ ⟨rfl, ha⟩, fun ⟨e, h⟩ => ⟨c.2, h, by rw [← e]⟩⟩
theorem part_set {β : Type} [DecidableEq β] [DecidableEq (Fin n × β)] {P : Finset (Fin n × β)} {P' : Finset β} :
    ((∀ x ∈ P, x.1 = j) ∧ P.image Prod.snd = P') ↔ P = P'.image (j, ·) := by
  constructor
  · rintro ⟨h, rfl⟩
    ext c; rw [mem_tagged, mem_image]
    exact ⟨fun hc => ⟨h c hc, c, hc, rfl⟩, fun ⟨e, x, hx, e'⟩ => by rwa [show c = x from Prod.ext (e.trans (h x hx).symm) e'.symm]⟩
  · rintro rfl
    refine ⟨fun x hx => (mem_tagged.1 hx).1, ?_⟩
    ext c; simp
theorem Committee.part_iff {c : Committee (τ.copies n)} {c' : Committee τ} : c.part j = some c' ↔ c = c'.tag j := by
  obtain ⟨T, P, l⟩ := c; obtain ⟨T', P', l'⟩ := c'
  simp only [Committee.part, Committee.tag, Option.ite_none_right_eq_some, Option.some.injEq, Committee.mk.injEq,
    ← part_set]
  tauto
theorem Holding.part_iff {h : Holding (τ.copies n)} {h' : Holding τ} : h.part j = some h' ↔ h = h'.tag j := by
  obtain ⟨⟨a, key⟩, c⟩ := h; obtain ⟨key', c'⟩ := h'
  simp only [Holding.part, Holding.tag, Option.ite_none_right_eq_some, Option.map_eq_some_iff, Committee.part_iff,
    Holding.mk.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨e, _, e₁, e₂, e₃⟩ => ⟨⟨e, e₂⟩, e₃ ▸ e₁⟩, fun ⟨⟨e, e₂⟩, e₁⟩ => ⟨e, c', e₁, e₂, rfl⟩⟩
theorem Request.part_iff {r : Request (τ.copies n)} {r' : Request τ} : r.part j = some r' ↔ r = r'.tag j := by
  obtain ⟨h, D, m, aux⟩ := r; obtain ⟨h', D', m', aux'⟩ := r'
  simp only [Request.part, Request.tag, Option.bind_eq_bind, Option.bind_eq_some_iff, Holding.part_iff,
    Option.ite_none_right_eq_some, Option.some.injEq, Request.mk.injEq, ← part_set]
  exact ⟨fun ⟨_, e, a, b, c, d⟩ => ⟨b ▸ e, ⟨a, c⟩, d⟩, fun ⟨e, ⟨a, c⟩, d⟩ => ⟨h', e, a, rfl, c, d⟩⟩
theorem Command.part_iff {t : Command (τ.copies n)} {t' : Command τ} : t.part j = some t' ↔ t = t'.tag j := by
  cases t <;> cases t' <;> simp [Command.part, Command.tag, Option.bind_eq_some_iff, Committee.part_iff, Holding.part_iff,
    Request.part_iff]
theorem Committee.strip_tag (c : Committee τ) : (c.tag j).strip = c := by
  obtain ⟨T, P, l⟩ := c
  simp only [Committee.strip, Committee.tag, Committee.mk.injEq, true_and, and_true]
  ext a; simp
theorem Holding.strip_tag (h : Holding τ) : (h.tag j).strip = h :=
  congrArg (Holding.mk h.key) (Committee.strip_tag h.com)
theorem card_tagged (c : Committee τ) (Q : Fin n × τ.Card → Prop) [DecidablePred Q] [DecidablePred fun x => Q (j, x)] :
    #{x ∈ (c.tag j).parties | Q x} = #{x ∈ c.parties | Q (j, x)} := by
  rw [← card_image_of_injective {x ∈ c.parties | Q (j, x)} (Prod.mk_right_injective j)]
  congr 1; ext x
  simp only [Committee.tag, mem_filter, mem_tagged]
  exact ⟨fun ⟨⟨e, h⟩, q⟩ => ⟨e, h, by rw [← e]; exact q⟩, fun ⟨e, h, q⟩ => ⟨⟨e, h⟩, by rw [← e] at q; exact q⟩⟩
end Common.Threshold

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} {S : Scheme τ O RO} {j : Fin n} {C : Finset (Fin n × τ.Id)}
  {gc : Config (S.copies n)} {k : Others S n} {gs : Config S} {f : Committee τ → ℕ}
namespace Mirror

theorem started' (hm : Mirror S j C gc k gs) {i run t} : gs.log.Started i run t ↔ gc.log.Started (j, i) run (t.tag j) := by
  simp only [hm.started, Command.part_iff, exists_eq_left]
theorem party (hm : Mirror S j C gc k gs) {c : τ.Card} {P : Fin n × τ.Id → Prop} :
    gc.log.Party (j, c) P ↔ gs.log.Party c fun i => P (j, i) := by
  simp only [Log.Party, hm.pubj, Prod.mk.injEq]
  exact ⟨fun ⟨⟨a, i⟩, ⟨e, e'⟩, p⟩ => by cases e; exact ⟨i, e', p⟩, fun ⟨i, e, p⟩ => ⟨(j, i), ⟨rfl, e⟩, p⟩⟩
theorem honest (hm : Mirror S j C gc k gs) {h : Holding (τ.copies n)} {h' : Holding τ} {c : τ.Card} :
    (Model.ofCopies S f).Honest gc.log h (j, c) ↔ (Model.static f : Model S).Honest gs.log h' c := by
  simp only [Model.Honest, Model.ofCopies, Model.static, false_and, not_false_eq_true, and_true, hm.party, hm.corrupt,
    hm.corruptj]
theorem enough (hm : Mirror S j C gc k gs) {h : Holding τ} {P : τ.Card → Prop} {P' : Fin n × τ.Card → Prop}
    (hP : ∀ c, P c → P' (j, c)) (e : (Model.static f : Model S).Enough gs.log h P) :
    (Model.ofCopies S f).Enough gc.log (h.tag j) P' := by
  refine le_trans e (le_trans (card_le_card fun c hc => ?_) (card_tagged (j := j) h.com _).ge)
  rw [mem_filter] at hc ⊢
  exact ⟨hc.1, hc.2.imp (hP c) fun a b => a (hm.honest.1 b)⟩
theorem fit (hm : Mirror S j C gc k gs) {h : Holding τ} (e : (Model.ofCopies S f).Fit gc.log (h.tag j)) :
    (Model.static f : Model S).Fit gs.log h := by
  have c : #{c ∈ (h.com.tag j).parties | ¬ (Model.ofCopies S f).Honest gc.log (h.tag j) c} =
      #{c ∈ h.com.parties | ¬ (Model.static f : Model S).Honest gs.log h c} := by
    rw [card_tagged]; congr 1; ext c; simp only [mem_filter, hm.honest (h' := h)]
  have e₂ : _ ≤ f (h.com.tag j).strip := e.2
  rw [Committee.strip_tag] at e₂
  exact ⟨c ▸ e.1, c ▸ e₂⟩
theorem agreed (hm : Mirror S j C gc k gs) {s : Bool} {h : Holding τ} {new : Committee τ}
    (a : (Model.static f : Model S).Agreed gs.log s h new) : (Model.ofCopies S f).Agreed gc.log s (h.tag j) (new.tag j) := by
  obtain ⟨aux, a⟩ := a
  refine ⟨aux, ?_⟩
  have hp (c : τ.Card) (p : gs.log.Party c fun i => ∃ run, gs.log.Started i run (.reshare h new aux)) :
      gc.log.Party (j, c) fun y => ∃ run, gc.log.Started y run (.reshare (h.tag j) (new.tag j) aux) := by
    rw [hm.party]; simp only [hm.started'] at p; exact p
  cases s
  · obtain ⟨c, hc, p⟩ := a; exact ⟨(j, c), mem_tagged.2 ⟨rfl, hc⟩, hp c p⟩
  · exact hm.enough hp a
theorem reach (hm : Mirror S j C gc k gs) {s : Bool} {h₀ h : Holding τ} (r : (Model.static f : Model S).Reach gs.log s h₀ h) :
    (Model.ofCopies S f).Reach gc.log s (h₀.tag j) (h.tag j) := by
  induction r with
  | first => exact .first
  | next _ a ih => exact .next ih (hm.agreed a)
theorem line (hm : Mirror S j C gc k gs) {s : Bool} {h₀ h : Holding τ} (r : (Model.static f : Model S).Line gs.log s h₀ h) :
    (Model.ofCopies S f).Line gc.log s (h₀.tag j) (h.tag j) := by
  induction r with
  | first => exact .first
  | next _ a hc p ih =>
    refine .next ih (hm.agreed a) (mem_tagged.2 ⟨rfl, hc⟩) (hm.party.2 ?_)
    simp only [hm.started', hm.noted] at p; exact p
/-- A key of copy `j` that counts in the copies game belongs to a committee of copy `j`, and counts in the single game. -/
theorem born (hm : Mirror S j C gc k gs) {h : Holding (τ.copies n)} (hj : h.key.1 = j) (b : gc.log.Born h) :
    ∃ h' : Holding τ, h = h'.tag j ∧ gs.log.Born h' := by
  rcases b with ⟨h', e, g⟩ | ⟨c, hc, y, hy, run, aux, hs, hn⟩
  · exact ⟨h', Holding.part_iff.1 (hj ▸ e), .inl (by rw [hm.pubj, ← hj]; exact g)⟩
  · obtain ⟨z, hz⟩ := hm.tagged _ _ _ hn
    have e : y.1 = j := by
      cases z <;> simp only [Note.tag, reduceCtorEq, Note.key.injEq] at hz
      rw [← hj, hz]
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hm.within _ _ _ hs)
    obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨j', i⟩ := y
    obtain ⟨⟨j'', key⟩, com⟩ := h
    cases e; cases hj
    obtain rfl := Committee.part_iff.1 hc'
    exact ⟨⟨key, c'⟩, rfl, .inr ⟨c.2, (mem_tagged.1 hc).2, i, by rw [hm.pubj, ← hy], run, aux,
      hm.started'.2 hs, (hm.noted _ _ (.key key)).2 hn⟩⟩
theorem approved (hm : Mirror S j C gc k gs) {c : τ.Card} {r : Request τ} :
    gs.log.Approved c r ↔ gc.log.Approved (j, c) (r.tag j) := by
  simp only [Log.Approved, hm.party, hm.started']; rfl
theorem released (hm : Mirror S j C gc k gs) {y : τ.Mark} {c : τ.Card} {r : Request τ} :
    gs.log.Released y c r ↔ gc.log.Released y (j, c) (r.tag j) := by
  simp only [Log.Released, hm.party, hm.started', hm.noted]; rfl
theorem answered (hm : Mirror S j C gc k gs) {c : τ.Card} {r : Request τ} :
    gs.log.Answered c r ↔ gc.log.Answered (j, c) (r.tag j) := by
  simp only [Log.Answered, hm.released]
theorem echoed (hm : Mirror S j C gc k gs) {c : τ.Card} {r : Request τ} :
    gs.log.Echoed c r ↔ gc.log.Echoed (j, c) (r.tag j) := by
  simp only [Log.Echoed, hm.party, hm.noted, Option.mem_def, Option.map_eq_some_iff]
  exact ⟨fun h x ⟨a, ha, e⟩ => e ▸ h a ha, fun h a ha => h _ ⟨a, ha, rfl⟩⟩
/-- Only a machine of copy `j` answers a request of copy `j`. -/
theorem answered_copy (hm : Mirror S j C gc k gs) {c : Fin n × τ.Card} {r : Request τ}
    (a : gc.log.Answered c (r.tag j)) : c.1 = j := by
  obtain ⟨-, y, hy, run, hs, -⟩ := a
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (hm.within _ _ _ hs)
  obtain ⟨r', hr', -⟩ := Option.map_eq_some_iff.1 ht
  rw [← hy]
  exact (congrArg (·.share.key.1) (Request.part_iff.1 hr')).symm
/-- Excuses in the single game are excuses in the copies game. -/
theorem trivial (hm : Mirror S j C gc k gs) {d : τ.Card → Request τ → Prop}
    {d' : Fin n × τ.Card → Request (τ.copies n) → Prop} (hd : ∀ c r, d c r → d' (j, c) (r.tag j)) {exact : Bool}
    {h : Holding τ} {m : τ.Msg} {l : Fin 5} (t : (Model.static f : Model S).Trivial gs.log d exact h m l) :
    (Model.ofCopies S f).Trivial gc.log d' exact (h.tag j) m l := by
  have hr {r : Request τ} (e : r.share = h ∧ r.msg = m) : (r.tag j).share = h.tag j ∧ (r.tag j).msg = m :=
    ⟨congrArg (Holding.tag j) e.1, e.2⟩
  have hx (r : Request τ) (third : Bool) (e : exact → ∀ c, (Model.static f : Model S).Honest gs.log h c →
      gs.log.Answered c r → c ∈ r.signers ∧ (third → gs.log.Echoed c r)) : exact → ∀ c,
      (Model.ofCopies S f).Honest gc.log (h.tag j) c → gc.log.Answered c (r.tag j) →
      c ∈ (r.tag j).signers ∧ (third → gc.log.Echoed c (r.tag j)) := by
    rintro hx ⟨j', c⟩ hh ha
    obtain rfl : j' = j := hm.answered_copy ha
    obtain ⟨hs, he⟩ := e hx c (hm.honest.1 hh) (hm.answered.2 ha)
    exact ⟨mem_tagged.2 ⟨rfl, hs⟩, fun t => hm.echoed.1 (he t)⟩
  fin_cases l
  · obtain ⟨r, e, c, hc, a⟩ := t; exact ⟨r.tag j, hr e, (j, c), mem_tagged.2 ⟨rfl, hc⟩, hd c r a⟩
  · exact hm.enough (fun c ⟨r, e, a⟩ => ⟨r.tag j, hr e, hd c r a⟩) t
  · obtain ⟨r, e, a⟩ := t; exact ⟨r.tag j, hr e, hm.enough (fun c => hd c r) a⟩
  · obtain ⟨r, e, a, b, x⟩ := t
    refine ⟨r.tag j, hr e, hm.enough (fun c => hd c r) a, ?_, hx r true x⟩
    rintro ⟨j', c⟩ hc hh he
    obtain ⟨rfl, hc'⟩ := mem_tagged.1 hc
    exact hd c r (b c hc' (hm.honest.1 hh) (hm.echoed.2 he))
  · obtain ⟨r, e, a, b, x⟩ := t
    refine ⟨r.tag j, hr e, hm.enough (fun c => hd c r) a, ?_, hx r false x⟩
    rintro ⟨j', c⟩ hc hh
    obtain ⟨rfl, hc'⟩ := mem_tagged.1 hc
    exact hd c r (b c hc' (hm.honest.1 hh))
theorem new (hm : Mirror S j C gc k gs) {d : τ.Card → Request τ → Prop}
    {d' : Fin n × τ.Card → Request (τ.copies n) → Prop} (hd : ∀ c r, d c r → d' (j, c) (r.tag j)) {exact : Bool}
    {l : Fin 5} {h : Holding τ} {m : τ.Msg} {s : τ.Sig} (a : (Model.ofCopies S f).New gc.log d' exact l ⟨h.tag j, m, s⟩) :
    (Model.static f : Model S).New gs.log d exact l ⟨h, m, s⟩ := fun _ hl t => a _ (hm.line hl) (hm.trivial hd t)
end Mirror
end Common.Threshold

/-! ## The theorem -/
namespace Common
open Classical Function
variable {Q Q' α β σ' : Type} {R : Q → Type} {R' : Q' → Type}
theorem Prog.Le.exchange (s : Prog Q R α) (hs : s.Calls (fun _ => true) 0) {n : ℕ} (j : Fin n)
    (K : (Fin n → α) → Prog Q R Prop) :
    ((each n fun _ => s).bind K).Le (s.bind fun x => (each n fun _ => s).bind fun r => K (update r j x)) := fun σ h t => by
  rw [Prog.law0_each s hs, Prog.lawWith_law0 h s hs, PMF.each_update _ n j]
  simp only [Prog.law0_each s hs, le_refl]
theorem Prog.Le.via_serve (p : Prog Q R α) (hp : p.Calls (fun _ => true) 0) (g : (x : Q) → Prog Q' R' (R x))
    (h' : (x : Q') → σ' → Prog Q R (R' x × σ')) (t : σ') (K : α × σ' → Prog Q R Prop) :
    (p.bind fun a => K (a, t)).Le (((p.via g).serve h' t).bind K) := fun σ h s => by
  rw [Prog.lawWith_law0 h p hp, Prog.lawWith_via_serve_law0 g h' h p hp]
end Common

namespace Common.Threshold
open Classical Finset Function
variable {τ : Types} {O α : Type} {RO : O → Type} {n : ℕ} {S : Scheme τ O RO}

/-- The copies game against the single game under the reduction for copy `j`. -/
theorem mirror_game (hS : S.setup.Calls (fun _ => true) 0) (f : Committee τ → ℕ) (j : Fin n) (C : Finset (Fin n × τ.Id))
    (A : Adversary (S.copies n) (Forgery (τ.copies n))) (K₁ : Goal (S.copies n) (Forgery (τ.copies n)))
    (K₂ : Goal S (Forgery τ))
    (hK : ∀ a gc k gs, Mirror S j C gc k gs → (K₁ a gc).Le (K₂ ⟨a.origin.strip, a.msg, a.sig⟩ gs)) :
    ((Model.ofCopies S f).game C K₁ A).Le
      ((Model.static f : Model S).game ((C.filter (·.1 = j)).image Prod.snd) K₂ (single S j C A)) := by
  simp only [Model.game, Model.play, single, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left,
    Prog.serve_bind]
  refine (Prog.Le.exchange S.setup hS j _).trans (Prog.Le.bind fun x => ?_)
  refine Prog.Le.trans (Prog.Le.bind fun r => ?_) (Prog.Le.via_serve _ (Prog.calls_each _ hS n) _ _ _ _)
  obtain ⟨p, st, sh⟩ := x
  have hpub : (fun i => (update r j (p, st, sh) i).1) = update (fun i => (r i).1) j p := by
    funext i; by_cases e : i = j
    · subst e; simp
    · simp [e]
  have hin : (fun y : Fin n × τ.Id => if y ∈ C then some ((update r j (p, st, sh) y.1).2.1 y.2) else none) =
      fun y => if y ∈ C then (if y.1 = j then (if y.2 ∈ (C.filter (·.1 = j)).image Prod.snd then some (st y.2) else none)
        else some ((r y.1).2.1 y.2)) else none := by
    funext y; by_cases hy : y ∈ C
    · by_cases e : y.1 = j
      · have : y.2 ∈ (C.filter (·.1 = j)).image Prod.snd := mem_image_of_mem _ (mem_filter.2 ⟨hy, e⟩)
        simp [hy, e, this]
      · simp [hy, e]
    · simp [hy]
  simp only [Prog.serve_serve, Prog.bind_map', Prog.serve, Prog.bind_ret_left]
  rw [hpub, hin]
  refine Prog.Le.serve_sim _ (copyJoint S (.static f) j) (fun gc s => Mirror S j C gc s.1 s.2) (fun _ => False)
    (fun x gc s hm _ => ?_) (fun _ _ h => h.elim) K₁ (fun a s => K₂ ⟨a.origin.strip, a.msg, a.sig⟩ s.2)
    (fun a gc s hm _ => hK a gc s.1 s.2 hm) (fun _ _ h => h.elim) _ _ _ (.inl ?_)
  · have key {ρ : Type} {p₁ : Prog O RO (ρ × Config (S.copies n))} {p₂ : Prog O RO (ρ × Others S n × Config S)}
        (h : ∃ P, p₁ = Prod.fst <$> P ∧ p₂ = Prod.snd <$> P ∧ Leaves (Follows S j C) P) :
        ∃ P, p₁ = Prod.fst <$> P ∧ p₂ = Prod.snd <$> P ∧
          Leaves (fun r => (r.1.1 = r.2.1 ∧ Mirror S j C r.1.2 r.2.2.1 r.2.2.2) ∨ False) P :=
      let ⟨P, a, b, c⟩ := h; ⟨P, a, b, c.mono fun _ => .inl⟩
    cases x with
    | oracle o => exact key (mirror_oracle f _ j C o gc s.1 s.2 hm)
    | step y run x => exact key (mirror_step f y run x hm)
    | corrupt y => exact key (mirror_corrupt f _ j C y gc s.1 s.2 hm)
    | ideal c a => exact key (mirror_ideal f _ j C c a gc s.1 s.2 hm)
  · exact
    { pub := rfl
      pubj := (update_self j p fun i => (r i).1).symm
      state := fun y hy => by simp [hy]
      statej := fun i => by simp
      shared := fun j' hj => by simp [hj]
      sharedj := by simp
      bad := fun _ => Iff.rfl
      corrupt := fun y => by simp [Log.Corrupt]
      corruptj := fun i => by simp [Log.Corrupt]
      begun := fun y run => by simp [Log.Started]
      started := fun i run t => by simp [Log.Started]
      noted := fun i run z => by simp [Log.Noted]
      within := fun y run t h => by simp [Log.Started] at h
      tagged := fun y run z h => by simp [Log.Noted] at h }

theorem copies_forged (hS : S.setup.Calls (fun _ => true) 0) (f : Committee τ → ℕ) (E : Env O RO)
    (C : Finset (Fin n × τ.Id)) (A : Adversary (S.copies n) (Forgery (τ.copies n))) (l : Fin 5)
    (Pn : Log (S.copies n) → Forgery (τ.copies n) → Prop) (P : Log S → Forgery τ → Prop)
    (hP : ∀ j gc k gs (h : Holding τ) m s, Mirror S j C gc k gs → Pn gc.log ⟨h.tag j, m, s⟩ → P gs.log ⟨h, m, s⟩) :
    (Model.ofCopies S f).adv E C ((Model.ofCopies S f).forged l Pn) A ≤ ∑ j, (Model.static f : Model S).adv E
      ((C.filter (·.1 = j)).image Prod.snd) ((Model.static f : Model S).forged l P) (single S j C A) := by
  set Mn := Model.ofCopies S f
  let q : Prog O RO ((Forgery (τ.copies n) × Config (S.copies n)) × Prop) := (Mn.play C A).bind fun r =>
    (fun v => (r, v)) <$> (S.copies n).verify r.2.log.pub r.1.origin.key r.1.msg r.1.sig
  let F (b : (Forgery (τ.copies n) × Config (S.copies n)) × Prop) : Prop :=
    (b.2 ∧ Mn.Protects b.1.2.log (strictAt l) b.1.1.origin) ∧ Pn b.1.2.log b.1.1
  have hgame : Mn.game C (Mn.forged l Pn) A = q.bind fun b => .ret (F b) := by
    simp only [q, F, Model.game, Model.forged, Model.valid, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind_assoc,
      Prog.bind_ret_left]
  have hgood (j : Fin n) : q.bind (fun b => .ret (F b ∧ b.1.1.origin.key.1 = j)) = Mn.game C (fun a g =>
      (Mn.valid g.log l a).bind fun ok => .ret ((ok ∧ Pn g.log a) ∧ a.origin.key.1 = j)) A := by
    simp only [q, F, Model.game, Model.valid, Prog.bind_eq, Prog.map_eq, Prog.pure_eq, Prog.bind_assoc,
      Prog.bind_ret_left]
  unfold Model.adv
  rw [hgame]
  refine (pr_le_sum E q (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) q) F
    (fun j b => F b ∧ b.1.1.origin.key.1 = j) univ fun b _ hF => ⟨_, mem_univ _, hF, rfl⟩).trans (sum_le_sum fun j _ => ?_)
  rw [hgood]
  refine Prog.Le.pr E (mirror_game hS f j C A _ _ fun a gc k gs hm => ?_)
  by_cases hj : a.origin.key.1 = j
  · simp only [Model.forged, Model.valid, Prog.bind_eq, Prog.pure_eq, Prog.bind_assoc, Prog.bind_ret_left, hm.pubj, ← hj]
    refine Prog.Le.bind fun v => Prog.Le.ret fun ⟨⟨⟨hv, hp⟩, hn⟩, _⟩ => ?_
    obtain ⟨h, m, s⟩ := a
    obtain ⟨h', e, hb⟩ := hm.born hj hp.1
    obtain rfl : h = h'.tag j := e
    simp only [Holding.strip_tag]
    exact ⟨⟨hv, hb, fun h'' r => hm.fit (hp.2 _ (hm.reach r))⟩, hP j gc k gs h' m s hm hn⟩
  · exact (Prog.Never.bind (Leaves.of_forall (fun ok => Prog.Never.ret fun h => hj h.2) _)).le _

theorem Proof.copies : Copies := by
  intro τ O RO S n f E C A l hS
  exact ⟨copies_forged hS f E C A l _ _ fun j gc k gs h m s hm a => hm.new (fun c r => hm.approved.1) a,
    copies_forged hS f E C A l _ _ fun j gc k gs h m s hm a => hm.new (fun c r => hm.answered.1) a,
    copies_forged hS f E C A l _ _ fun j gc k gs h m s hm a y => hm.new (fun c r => hm.released.1) (a y)⟩
end Common.Threshold
