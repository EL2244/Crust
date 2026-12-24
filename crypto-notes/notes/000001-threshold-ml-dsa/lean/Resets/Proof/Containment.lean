import Resets.Statement.Contained
import Common.Threshold.Proof.Guess
import Common.Tools.Calls
/-! # Containment -/
noncomputable section
namespace Resets
open Classical Function Common Common.Threshold
variable {τ : Types} {O α β : Type} {RO : O → Type} {S S' : Scheme τ O RO}

/-- One step with its coins, on the oracles and the shared state. -/
def once (S : Scheme τ O RO) (bad : τ.Id → Prop) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) (s : S.State) (z : S.Shared) :
    Prog O RO (((S.Out × List (Note τ)) × S.State) × S.Shared) := do
  (S.step i run x (← sample S.coins) s).serve (S.link bad i) z
theorem answer_once (M : Model S) {i run x} {g : Config S}
    (c : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) :
    M.answer (.step i run x) g = (fun r => (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2),
      update g.state i r.1.2, r.2⟩)) <$> once S g.log.Corrupt i run x (g.state i) g.shared := by
  simp only [Model.answer]; rw [if_pos c]; rfl
theorem serve_moves' (M : Model S) (p : Prog O RO α) (g : Config S) :
    (Fault.moves p).serve M.answer g = (·, g) <$> p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)

/-- What the proof needs of a fault. -/
structure Fault.Tame (F : Fault S S') (E : Finset τ.Id) (lift : (ℕ → Prop) → S.State → S'.State)
    (Near : S'.Shared → S'.Shared → Prop) (Ok : S'.State → Prop) : Prop where
  fine : ∀ s, Ok (F.first s)
  setup : ∃ z : S.Shared → S'.Shared, S'.setup = (fun r => (r.1, fun i => F.first (r.2.1 i), z r.2.2)) <$> S.setup ∧
    ∀ a, Near (z a) F.start
  first : ∀ s, F.first s = lift (fun _ => False) s
  core : ∀ b s, F.core (lift b s) = s
  hear : ∀ o, F.hear (F.say o) = some o
  left : ∀ r x k t, F.down r x = some (k, .inl t) → x = .inl t
  same : ∀ r r' x x' k y y', F.down r x = some (k, y) → F.down r' x' = some (k, y') → r = r'
  ideal : ∀ bad c x z z', (∀ i ∈ c, bad i) → Near z z' → ∃ P : Prog O RO (S'.Ans x × S'.Shared × S'.Shared),
    S'.ideal bad c x z = (fun r => (r.1, r.2.1)) <$> P ∧ S'.ideal bad c x z' = (fun r => (r.1, r.2.2)) <$> P ∧
    Leaves (fun r => Near r.2.1 r.2.2) P
  inside : ∀ bad, ∀ i ∈ E, ∀ run x s z z', (∀ y ∈ x.getRight?, ∀ j ∈ F.source y, j ∈ E) → Ok s → Near z z' →
    ∃ P : Prog O RO (_ × S'.Shared × S'.Shared), once S' bad i run x s z = (fun r => (r.1, r.2.1)) <$> P ∧
      once S' bad i run x s z' = (fun r => (r.1, r.2.2)) <$> P ∧ Leaves (fun r => Ok r.1.2 ∧ Near r.2.1 r.2.2) P
  outside : ∀ bad bad', ∀ i ∉ E, ∀ (b : ℕ → Prop) run x k y s z z' zs, F.down run x = some (k, y) →
    (F.strict → x.isRight → b run) → (x.isLeft → ¬ b run) → Near z z' →
    ∃ P : Prog O RO (((S.Out × List (Note τ)) × S.State) × S'.Shared),
      once S' bad i run x (lift b s) z = (fun r => (((F.say r.1.1.1, r.1.1.2),
        lift (fun q => x.isLeft ∧ q = run ∨ b q) r.1.2), r.2)) <$> P ∧
      once S bad' i k y s zs = (fun r => (r.1, zs)) <$> P ∧ Leaves (fun r => Near r.2 z') P

structure Follows (F : Fault S S') (C E : Finset τ.Id) (lift : (ℕ → Prop) → S.State → S'.State)
    (Near : S'.Shared → S'.Shared → Prop) (Ok : S'.State → Prop) (g : Config S') (k : Fault.Held S') (gs : Config S) : Prop where
  log : gs.log = F.view C E g.log
  cor : ∀ i, g.log.Corrupt i ↔ i ∈ C
  held : ∀ i ∈ E, k.state i = some (g.state i) ∧ Ok (g.state i)
  out : ∀ i ∉ E, g.state i = lift (fun r => (i, r) ∈ k.begun) (gs.state i)
  begun : ∀ i r, (i, r) ∈ k.begun ↔ ∃ t, g.log.Started i r t
  near : Near g.shared k.shared

theorem Fault.Tame.contained {F : Fault S S'} {lift} {Near : Finset τ.Id → S'.Shared → S'.Shared → Prop}
    {Ok : Finset τ.Id → S'.State → Prop} (tame : ∀ E, F.Tame E lift (Near E) (Ok E)) : F.Contained := by
  intro α f env C E win A
  have T := tame E
  obtain ⟨z₀, hz, hz'⟩ := T.setup
  refine Prog.Le.pr env ?_
  simp only [Model.game, Model.play, Fault.reduction, hz, Prog.bind_eq, Prog.bind_assoc, Prog.bind_map']
  refine Prog.Le.bind fun ⟨pub, state, shared⟩ => ?_
  simp only [serve_map, Prog.serve_serve, Prog.bind_map']
  have hin : (fun i => if i ∈ C then Option.map F.first (if i ∈ C ∪ E then some (state i) else none) else none) =
      fun i => if i ∈ C then some (F.first (state i)) else none := funext fun i => by by_cases h : i ∈ C <;> simp [h]
  rw [hin]
  refine Prog.Le.serve_sim _ _ (fun g (s : Fault.Held S' × Config S) => Follows F C E lift (Near E) (Ok E) g s.1 s.2) (fun _ => False)
    (fun x g ⟨k, gs⟩ h _ => ?_) (fun _ _ h => h.elim) (fun a g => win a (F.view C E g.log) fun i => F.core (g.state i))
    (fun a s => win a s.2.log fun i => s.2.state i)
    (fun a g s h _ => by simp only [h.log, fun i : {i // i ∉ E} => h.out i i.2, T.core]; exact Prog.Le.refl _) (fun _ _ h => h.elim) _ _ _ (.inl ?_)
  swap
  · exact ⟨by simp [Fault.view, List.filterMap_map], by simp [Log.Corrupt], fun i hi => ⟨by simp [hi], T.fine _⟩,
      fun i _ => by simp [T.first], by simp [Log.Started], hz' _⟩
  replace h : Follows F C E lift (Near E) (Ok E) g k gs := h
  have bad : g.log.Corrupt = (· ∈ C) := funext fun i => propext (h.cor i)
  have hb : ∀ i, (fun r => (i, r) ∈ k.begun) = fun r => ∃ t, g.log.Started i r t := fun i =>
    funext fun r => propext (h.begun i r)
  have begun' : ∀ i run x o n j r, (j, r) ∈ (if Sum.isLeft x then (i, run) :: k.begun else k.begun) ↔
      ∃ t, (g.log.add (.step i run x o n)).Started j r t := fun i run x o n j r => by
    have := h.begun j r
    rcases x with t | y <;> simp [Log.Started, Log.add, exists_or] at this ⊢ <;> simp [this]
  cases x with
  | oracle o => exact ⟨(fun r => ((r, g), (r, k, gs))) <$> call o, rfl, rfl, fun _ => .inl ⟨rfl, h⟩⟩
  | corrupt i =>
    exact ⟨.ret ((none, g), (none, k, gs)), by simp [Model.answer, Fault.model, Model.static]; rfl, rfl, .inl ⟨rfl, h⟩⟩
  | ideal c x =>
    by_cases d : ∀ i ∈ c, i ∈ C
    · obtain ⟨P, e1, e2, e3⟩ := T.ideal (· ∈ C) c x _ _ d h.near
      refine ⟨(fun r => ((some r.1, { g with shared := r.2.1 }), (some r.1, { k with shared := r.2.2 }, gs))) <$> P, ?_, ?_,
        Leaves.map _ (e3.mono fun r n => .inl ⟨rfl, { h with near := n }⟩)⟩
      · simp only [Model.answer, bad]; rw [if_pos d, e1]; simp only [Functor.map_map]
      · simp only [Fault.host]; rw [if_pos d, e2, serve_map, serve_moves']; simp only [Functor.map_map]
    · exact ⟨.ret ((none, g), (none, k, gs)), by simp only [Model.answer, bad]; rw [if_neg d]; rfl,
        by simp only [Fault.host]; rw [if_neg d]; rfl, .inl ⟨rfl, h⟩⟩
  | step i run x =>
    have iff : (¬ g.log.Corrupt i ∧ (F.model E f).allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) ↔
        (i ∉ C ∧ F.Lets E (fun r => (i, r) ∈ k.begun) i run x ∧ (x.isLeft → (i, run) ∉ k.begun)) := by
      rw [h.cor, hb, h.begun, not_exists]; rfl
    by_cases d : i ∉ C ∧ F.Lets E (fun r => (i, r) ∈ k.begun) i run x ∧ (x.isLeft → (i, run) ∉ k.begun)
    swap
    · exact ⟨.ret ((none, g), (none, k, gs)), answer_step_stop _ _ _ _ _ (mt iff.1 d),
        by simp only [Fault.host]; rw [if_neg d]; rfl, .inl ⟨rfl, h⟩⟩
    rw [answer_once _ (iff.2 d), bad]
    have lets := d.2.1
    by_cases hi : i ∈ E
    · rw [Fault.Lets, if_pos hi] at lets
      obtain ⟨P, e1, e2, e3⟩ := T.inside (· ∈ C) i hi run x (g.state i) _ _ lets (h.held i hi).2 h.near
      refine ⟨(fun r => ((some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2.1⟩),
        (some r.1.1, ⟨update k.state i (some r.1.2), r.2.2, if x.isLeft then (i, run) :: k.begun else k.begun⟩, gs))) <$> P,
        by rw [e1]; simp only [Functor.map_map], ?_, Leaves.map _ (e3.mono fun r n => .inl ⟨rfl, ?_, ?_, ?_, ?_, ?_, n.2⟩)⟩
      · simp only [Fault.host]; rw [if_pos d, if_pos hi, (h.held i hi).1, Option.elim_some, serve_map, serve_moves']
        change _ <$> _ <$> _ <$> once S' _ _ _ _ _ _ = _
        rw [e2]; simp only [Functor.map_map]
      · simpa [Fault.view, Log.add, hi] using h.log
      · simpa [Log.Corrupt, Log.add] using h.cor
      · intro j hj; by_cases c : j = i
        · subst c; simpa using n.1
        · simpa [c] using h.held j hj
      · intro j hj
        have c : j ≠ i := fun c => hj (c ▸ hi)
        have := h.out j hj
        cases x <;> simpa [c] using this
      · exact begun' _ _ _ _ _
    · rw [Fault.Lets, if_neg hi] at lets
      obtain ⟨⟨r, y⟩, hd⟩ := Option.isSome_iff_exists.1 lets.1
      obtain ⟨P, e1, e2, e3⟩ := T.outside (· ∈ C) gs.log.Corrupt i hi (fun r => (i, r) ∈ k.begun) run x r y (gs.state i) _ _ gs.shared hd lets.2
        d.2.2 h.near
      have ok : ¬ gs.log.Corrupt i ∧ (Model.static f : Model S).allows gs.log i r y ∧
          (y.isLeft → ∀ t, ¬ gs.log.Started i r t) := by
        refine ⟨by simp [h.log, Fault.view, Log.Corrupt, d.1, hi]; rintro (_ | _) <;> simp [Option.bind_eq_some_iff],
          trivial, fun l t ⟨o, n, a⟩ => ?_⟩
        obtain ⟨t', rfl⟩ := Sum.isLeft_iff.1 l
        obtain rfl := T.left _ _ _ _ hd
        simp only [h.log, Fault.view, List.mem_append, List.mem_filterMap, List.mem_map, reduceCtorEq, and_false,
          exists_false, or_false] at a
        obtain ⟨_ | _, a1, a2⟩ := a
        swap; · cases a2
        rename_i j r' x' o' n'
        simp only [Option.ite_none_left_eq_some, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
          Option.some.injEq, Event.step.injEq] at a2
        obtain ⟨-, ⟨k1, y1⟩, b1, ⟨k2, y2⟩, b2, _, -, rfl, rfl, rfl, -⟩ := a2
        cases b1.symm.trans b2
        obtain rfl := T.same _ _ _ _ _ _ _ hd b1
        obtain rfl := T.left _ _ _ _ b1
        exact d.2.2 rfl ((h.begun _ _).2 ⟨_, _, _, a1⟩)
      refine ⟨(fun a => ((some (F.say a.1.1.1, a.1.1.2), ⟨g.log.add (.step i run x (F.say a.1.1.1) a.1.1.2),
          update g.state i (lift (fun q => x.isLeft ∧ q = run ∨ (i, q) ∈ k.begun) a.1.2), a.2⟩),
        (some (F.say a.1.1.1, a.1.1.2), { k with begun := if x.isLeft then (i, run) :: k.begun else k.begun },
          ⟨gs.log.add (.step i r y a.1.1.1 a.1.1.2), update gs.state i a.1.2, gs.shared⟩))) <$> P,
        by rw [h.out i hi, e1]; simp only [Functor.map_map], ?_,
        Leaves.map _ (e3.mono fun a n => .inl ⟨rfl, ?_, ?_, ?_, ?_, ?_, n⟩)⟩
      · simp only [Fault.host]
        rw [if_pos d, if_neg hi, hd, Option.elim_some, serve_map, serve_call, answer_once _ ok, e2]
        simp only [Functor.map_map]; rfl
      · simp [Fault.view, Log.add, hi, hd, T.hear, h.log]
      · simpa [Log.Corrupt, Log.add] using h.cor
      · intro j hj
        have c : j ≠ i := fun c => hi (c ▸ hj)
        simpa [c] using h.held j hj
      · intro j hj; by_cases c : j = i
        · subst c; cases x <;> simp
        · have := h.out j hj
          cases x <;> simpa [c] using this
      · exact begun' _ _ _ _ _

/-! ## The four faults -/
theorem all {P : β → Prop} (p : Prog O RO α) {k : α → Prog O RO β} (h : ∀ a, Leaves P (k a)) : Leaves P (p.bind k) :=
  Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun a _ => h a
/-- One program under one host from two states, whose answers agree on the calls that the program makes. -/
theorem serve_pair {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → Prog O RO (R x × σ)) (Near : σ → σ → Prop)
    (far : Q → Bool) (hh : ∀ x, far x = false → ∀ z z', Near z z' → ∃ P : Prog O RO (R x × σ × σ),
      h x z = (fun r => (r.1, r.2.1)) <$> P ∧ h x z' = (fun r => (r.1, r.2.2)) <$> P ∧ Leaves (fun r => Near r.2.1 r.2.2) P)
    {G : β → Prop} (p : Prog Q R β) (hp : p.Calls far 0) (hG : Leaves G p) (z z') (a : Near z z') :
    ∃ P : Prog O RO (β × σ × σ), p.serve h z = (fun r => (r.1, r.2.1)) <$> P ∧
      p.serve h z' = (fun r => (r.1, r.2.2)) <$> P ∧ Leaves (fun r => G r.1 ∧ Near r.2.1 r.2.2) P := by
  induction p generalizing z z' with
  | ret b => exact ⟨.ret (b, z, z'), rfl, rfl, hG, a⟩
  | draw l k ih =>
    choose P e1 e2 e3 using fun b => ih b (hp b) (hG b) z z' a
    exact ⟨.draw l P, congrArg _ (funext e1), congrArg _ (funext e2), e3⟩
  | ask x k ih =>
    have f : far x = false := by have := hp.1; cases c : far x <;> simp_all
    obtain ⟨P₀, a1, a2, a3⟩ := hh x f z z' a
    have := fun (r : R x × σ × σ) (n : Near r.2.1 r.2.2) => ih r.1 ((hp.2 r.1).mono (Nat.sub_le ..)) (hG r.1) _ _ n
    choose P e1 e2 e3 using this
    have key : ∀ (P₀ : Prog O RO (R x × σ × σ)), Leaves (fun r => Near r.2.1 r.2.2) P₀ → ∃ P : Prog O RO (β × σ × σ),
        (P₀.bind fun r => (k r.1).serve h r.2.1) = (fun r => (r.1, r.2.1)) <$> P ∧
        (P₀.bind fun r => (k r.1).serve h r.2.2) = (fun r => (r.1, r.2.2)) <$> P ∧
        Leaves (fun r => G r.1 ∧ Near r.2.1 r.2.2) P := by
      intro P₀ n
      induction P₀ with
      | ret r => exact ⟨P r n, e1 r n, e2 r n, e3 r n⟩
      | draw l k ih =>
        choose P e1 e2 e3 using fun b => ih b (n b)
        exact ⟨.draw l P, congrArg _ (funext e1), congrArg _ (funext e2), e3⟩
      | ask y k ih =>
        choose P e1 e2 e3 using fun b => ih b (n b)
        exact ⟨.ask y P, congrArg _ (funext e1), congrArg _ (funext e2), e3⟩
    simp only [Prog.serve, a1, a2, Prog.bind_map']
    exact key P₀ a3
/-- The steps of a machine in `E`, from two shared states. -/
theorem once_pair (Near : S'.Shared → S'.Shared → Prop) (far : O ⊕ S'.Ask → Bool) (bad i run x s) {G : S'.State → Prop}
    (hh : ∀ y, far (.inr y) = false → ∀ z z', Near z z' → ∃ P : Prog O RO (S'.Ans y × _ × _),
      S'.ideal bad (some i) y z = (fun r => (r.1, r.2.1)) <$> P ∧
      S'.ideal bad (some i) y z' = (fun r => (r.1, r.2.2)) <$> P ∧ Leaves (fun r => Near r.2.1 r.2.2) P)
    (hp : ∀ c, (S'.step i run x c s).Calls far 0) (hG : ∀ c, Leaves (fun r => G r.2) (S'.step i run x c s)) (z z')
    (a : Near z z') : ∃ P : Prog O RO (_ × S'.Shared × S'.Shared), once S' bad i run x s z = (fun r => (r.1, r.2.1)) <$> P ∧
      once S' bad i run x s z' = (fun r => (r.1, r.2.2)) <$> P ∧ Leaves (fun r => G r.1.2 ∧ Near r.2.1 r.2.2) P := by
  choose P e1 e2 e3 using fun c => serve_pair (S'.link bad i) Near far (fun
    | .inl o, _, z, z', n => ⟨(·, z, z') <$> call o, rfl, rfl, fun _ => n⟩
    | .inr y, f, z, z', n => hh y f z z' n) _ (hp c) (hG c) z z' a
  exact ⟨.draw S'.coins P, congrArg _ (funext e1), congrArg _ (funext e2), e3⟩

variable [IsEmpty S.Ask]
theorem once_plain (bad i run x s z) : once S bad i run x s z =
    .draw S.coins fun c => (runOn i run x c s).bind fun a => .ret (a, z) :=
  congrArg (Prog.draw _) (funext fun _ => serve_link ..)
theorem serve_lift {Z S₁ : Type} {V : Z → Type} (h : (x : O ⊕ (S.Ask ⊕ Z)) → S₁ → Prog O RO (Two RO (Two S.Ans V) x × S₁))
    (hh : ∀ o z, h (.inl o) z = (·, z) <$> call o) (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) β) {γ : Type}
    (k : β → Prog (O ⊕ (S.Ask ⊕ Z)) (Two RO (Two S.Ans V)) γ) (z : S₁) :
    ((S.lift p).bind k).serve h z = (p.via viaOracle).bind fun a => (k a).serve h z := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext ih)
  | ask x k ih =>
    rcases x with o | a
    · change (h (.inl o) z).bind _ = _
      rw [hh]; exact congrArg (Prog.ask o) (funext ih)
    · exact (IsEmpty.false a).elim
theorem lift_calls {Z : Type} {V : Z → Type} (o : O ⊕ (S.Ask ⊕ Z) → Bool) (h : ∀ x, o (.inl x) = false)
    (p : Prog (O ⊕ S.Ask) (Two RO S.Ans) β) : (S.lift (V := V) p).Calls o 0 := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih =>
    rcases x with x | a
    · exact ⟨(congrArg Bool.toNat (h x)).le, fun r => (ih r).mono (Nat.zero_le _)⟩
    · exact (IsEmpty.false a).elim
/-- Two stores that agree on `E`. -/
def Agree {X : Type} (E : Finset τ.Id) (z z' : S.Shared × (τ.Id → List X)) : Prop := ∀ i ∈ E, z.2 i = z'.2 i
omit [IsEmpty S.Ask] in
theorem Agree.put {X : Type} {E : Finset τ.Id} {z z' : S.Shared × (τ.Id → List X)} (a : Agree E z z') (own bad) {i}
    (hi : i ∉ E) (x : X) : Agree E (z.1, (Store.serve own bad (some i) (.put x) z.2).2) z' := by
  intro j hj
  have c : j ≠ i := fun c => hi (c ▸ hj)
  simp only [Store.serve]; split_ifs
  · exact a j hj
  · simpa [c] using a j hj
/-- A call of the store by a corrupt caller, or by a machine of `E` that reads in `E`. -/
theorem store_pair {X : Type} (E : Finset τ.Id) (own : Bool) (bad c) (x : S.Ask ⊕ Store (τ := τ) X) (z z')
    (hc : ∀ i ∈ c, bad i ∨ i ∈ E ∧ ∀ j n, x = .inr (.get j n) → own ∨ j ∈ E) (a : Agree E z z') :
    ∃ P : Prog O RO (Two S.Ans Store.Ans x × _ × _),
      S.withStore own bad c x z = (fun r => (r.1, r.2.1)) <$> P ∧ S.withStore own bad c x z' = (fun r => (r.1, r.2.2)) <$> P ∧
      Leaves (fun r => Agree E r.2.1 r.2.2) P := by
  rcases x with x | x
  · exact (IsEmpty.false x).elim
  have : (Store.serve own bad c x z'.2).1 = (Store.serve own bad c x z.2).1 ∧
      Agree E (z.1, (Store.serve own bad c x z.2).2) (z'.1, (Store.serve own bad c x z'.2).2) := by
    rcases c with _ | i
    · cases x <;> exact ⟨rfl, a⟩
    rcases x with x | ⟨j, n⟩ <;> simp only [Store.serve] <;> split_ifs with b
    · exact ⟨trivial, a⟩
    · refine ⟨trivial, fun j hj => ?_⟩
      by_cases c : j = i
      · subst c; simp [a j hj]
      · simpa [c] using a j hj
    · exact ⟨rfl, a⟩
    · obtain ⟨h1, h2⟩ := (hc i rfl).resolve_left fun y => b (.inl y)
      refine ⟨congrArg (·[n]?) (a j ?_).symm, a⟩
      exact (h2 j n rfl).elim (fun o => (not_not.1 fun y => b (.inr ⟨o, y⟩)) ▸ h1) id
  exact ⟨.ret ((Store.serve own bad c x z.2).1, (z.1, (Store.serve own bad c x z.2).2), z'.1, (Store.serve own bad c x z'.2).2),
    rfl, congrArg (fun a => Prog.ret (a, _)) this.1, this.2⟩

variable [Inhabited S.Shared]
theorem broken_tame {X Y Z : Type} (x₀ : X) (act : τ.Id → Y → X → S.State → Prog O RO (Z × X × S.State)) (E) :
    (Fault.broken S x₀ act).Tame E (fun _ s => s) (fun z z' => z.2 = z'.2) fun _ => True :=
  have ideal : ∀ bad c y (z z' : S.Shared × X), z.2 = z'.2 → ∃ P : Prog O RO ((broken S x₀ act).Ans y × _ × _),
      (broken S x₀ act).ideal bad c y z = (fun r => (r.1, r.2.1)) <$> P ∧
      (broken S x₀ act).ideal bad c y z' = (fun r => (r.1, r.2.2)) <$> P ∧ Leaves (fun r => r.2.1.2 = r.2.2.2) P := by
    rintro bad c (y | g) ⟨a, x⟩ ⟨a', _⟩ ⟨⟩
    · exact (IsEmpty.false y).elim
    by_cases d : ∃ i ∈ c, ¬ bad i
    · exact ⟨.ret (x, (a, g x), a', g x), congrArg Prog.ret (if_pos d), congrArg Prog.ret (if_pos d), rfl⟩
    · exact ⟨.ret (x₀, (a, x), a', x), congrArg Prog.ret (if_neg d), congrArg Prog.ret (if_neg d), rfl⟩
  { fine _ := trivial
    setup := ⟨fun z => (z, x₀), rfl, fun _ => rfl⟩
    first _ := rfl
    core _ _ := rfl
    hear _ := rfl
    left r x k c e := by rcases x with _ | _ | _ <;> simp_all [Fault.broken]
    same r r' x x' k y y' e e' := by rcases x with _ | _ | _ <;> rcases x' with _ | _ | _ <;> simp_all [Fault.broken]
    ideal bad c x z z' _ := ideal bad c x z z'
    inside bad i _ run x s z z' _ _ := once_pair (S' := broken S x₀ act) (G := fun _ => True) _ (fun _ => false) bad i run x s
      (fun y _ => ideal bad _ y) (fun _ => Prog.Calls.none _ _) (fun _ => Leaves.of_forall (fun _ => trivial) _) z z'
    outside bad bad' i _ b run x k y s z z' zs e _ _ a := by
      refine ⟨.draw S.coins fun c => (runOn i k y c s).bind fun a => .ret (a, z), ?_,
        by rw [once_plain]; simp only [Prog.map_eq, Prog.bind, Prog.bind_assoc], fun _ => all _ fun _ => a⟩
      rcases x with c | m | c <;> cases e <;> refine congrArg (Prog.draw _) (funext fun c => ?_) <;>
      · exact (serve_lift ((broken S x₀ act).link bad i) (fun _ _ => rfl) _ _ z).trans
          (by symm; exact (Prog.bind_assoc _ _ _).trans rfl) }

theorem supplied_tame (t : S.Tossed) (E) :
    (Fault.supplied S t).Tame E (fun _ s => (s, none)) (fun _ _ => True) fun _ => True where
  fine _ := trivial
  setup := ⟨id, rfl, fun _ => trivial⟩
  first _ := rfl
  core _ _ := rfl
  hear _ := rfl
  left r x k c e := by rcases x with _ | _ | _ <;> simp_all [Fault.supplied]
  same r r' x x' k y y' e e' := by rcases x with _ | _ | _ <;> rcases x' with _ | _ | _ <;> simp_all [Fault.supplied]
  ideal _ _ x := (IsEmpty.false (show S.Ask from x)).elim
  inside bad i _ run x s z z' _ _ := once_pair (S' := S.supplied t) (G := fun _ => True) (fun _ _ => True)
    (fun _ => false) bad i run x s
    (fun y => (IsEmpty.false (show S.Ask from y)).elim) (fun _ => Prog.Calls.none _ _)
    (fun _ => Leaves.of_forall (fun _ => trivial) _) z z'
  outside bad bad' i _ b run x k y s z z' zs e _ _ _ := by
    have e0 : (S.supplied t).link bad i = S.link bad i := by funext x z; cases x <;> rfl
    refine ⟨.draw S.coins fun c => (runOn i k y c s).bind fun a => .ret (a, z), ?_,
      by rw [once_plain]; simp only [Prog.map_eq, Prog.bind, Prog.bind_assoc], Leaves.of_forall (fun _ => trivial) _⟩
    rcases x with c | m | c <;> cases e <;> refine congrArg (Prog.draw _) (funext fun c => ?_) <;>
    · refine (serve_map (h := (S.supplied t).link bad i) _ _ z).trans ?_
      exact congrArg _ ((congrArg (fun h => Prog.serve h _ z) e0).trans (serve_link (S := S) bad i _ z))

theorem repeating_tame (t : S.Tossed) (E : Finset τ.Id) :
    (Fault.repeating S t).Tame E (fun _ s => (s, none)) (Agree E) fun s => ∀ p ∈ s.2, p.1 ∈ E where
  fine _ _ y := by cases y
  setup := ⟨fun z => (z, fun _ => []), rfl, fun _ _ _ => rfl⟩
  first _ := rfl
  core _ _ := rfl
  hear _ := rfl
  left r x k c e := by rcases x with _ | _ | _ <;> simp_all [Fault.repeating]
  same r r' x x' k y y' e e' := by rcases x with _ | _ | _ <;> rcases x' with _ | _ | _ <;> simp_all [Fault.repeating]
  ideal bad c x z z' hc := store_pair E false bad c x z z' fun i y => .inl (hc i y)
  inside bad i hi run x s z z' hs ok := by
    let far : O ⊕ (S.Ask ⊕ Store (τ := τ) S.Coins) → Bool | .inr (.inr (.get j _)) => j ∉ E | _ => false
    have tail : ∀ y c, Prog.Calls far ((S.lift (S.step i run y c s.1)).bind fun r =>
        (call (R := Two RO (Two S.Ans Store.Ans)) (.inr (.inr (.put c)))).bind fun _ =>
          .ret (((some r.1.1, r.1.2), r.2, none) : (Option S.Out × List (Note τ)) × S.State × Option (τ.Id × ℕ))) 0 :=
      fun y c => Prog.Calls.bind (a := 0) (b := 0) (lift_calls far (fun _ => rfl) _) fun _ => ⟨le_rfl, fun _ => trivial⟩
    refine once_pair (S' := S.repeating t) (G := fun s => ∀ p ∈ s.2, p.1 ∈ E) _ far bad i run x s
      (fun y f z z' => store_pair E false bad _ y z z' fun _ e => ?_)
      (fun c => ?_) (fun c => ?_) z z'
    · cases e
      exact .inr ⟨hi, fun j n e => .inr (by subst e; simpa [far] using f)⟩
    · obtain ⟨s, _ | ⟨j, n⟩⟩ := s <;> rcases x with x | x | x
      exacts [tail _ _, tail _ _, trivial, ⟨by simp [far, ok _ rfl], fun _ => (tail _ _).mono (Nat.zero_le _)⟩,
        ⟨by simp [far, ok _ rfl], fun _ => (tail _ _).mono (Nat.zero_le _)⟩, trivial]
    · have none : ∀ {γ δ : Type} (p : Prog (O ⊕ (S.Ask ⊕ Store (τ := τ) S.Coins)) (Two RO (Two S.Ans Store.Ans)) γ)
          {G : δ → Prop} {k : γ → Prog _ _ δ}, (∀ a, Leaves G (k a)) → Leaves G (p.bind k) := fun p _ _ h =>
        Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun a _ => h a
      have tail' : ∀ y c, Leaves (fun r => ∀ p ∈ r.2.2, p.1 ∈ E) ((S.lift (S.step i run y c s.1)).bind fun r =>
          (call (R := Two RO (Two S.Ans Store.Ans)) (.inr (.inr (.put c)))).bind fun _ =>
            .ret (((some r.1.1, r.1.2), r.2, .none) : (Option S.Out × List (Note τ)) × S.State × Option (τ.Id × ℕ))) :=
        fun y c => none _ fun _ _ _ y => by cases y
      obtain ⟨s, _ | ⟨j, n⟩⟩ := s <;> rcases x with x | x | x
      exacts [tail' _ _, tail' _ _, fun _ y => by cases y; exact hs _ rfl _ rfl, fun _ => tail' _ _, fun _ => tail' _ _,
        fun _ y => by cases y; exact hs _ rfl _ rfl]
  outside bad bad' i hi b run x k y s z z' zs e _ _ a := by
    refine ⟨.draw S.coins fun c => (runOn i k y c s).bind fun r =>
      .ret (r, z.1, (Store.serve false bad (some i) (.put c) z.2).2), ?_,
      by rw [once_plain]; simp only [Prog.map_eq, Prog.bind, Prog.bind_assoc], fun _ => all _ fun _ => a.put _ _ hi _⟩
    rcases x with c | m | c <;> cases e <;> refine congrArg (Prog.draw _) (funext fun c => ?_) <;>
    · exact (serve_lift ((S.repeating t).link bad i) (fun _ _ => rfl) _ _ z).trans
        (by symm; exact (Prog.bind_assoc _ _ _).trans rfl)

/-- The record of begun runs of a machine that no fault strikes. -/
def record (b : ℕ → Prop) (k : ℕ) : Option ℕ := if b (Nat.pair k 0) then some (Nat.pair k 0) else none
theorem restoring_tame (f : S.State → S.State) (keeps) (E) :
    (Fault.restoring S f keeps).Tame E (fun b s => (s, record b)) (Agree E) fun _ => True where
  fine _ := trivial
  setup := ⟨fun z => (z, fun _ => []), rfl, fun _ _ _ => rfl⟩
  first _ := Prod.ext rfl (funext fun _ => by simp [Fault.restoring, record])
  core _ _ := rfl
  hear _ := rfl
  left r x k c e := by rcases x with _ | _ | _ <;> simp_all [Fault.restoring]
  same r r' x x' k y y' e e' := by
    have : r.unpair = r'.unpair := by
      rcases x with _ | _ | _ <;> rcases x' with _ | _ | _ <;> simp_all [Fault.restoring, Prod.ext_iff]
    rw [← Nat.pair_unpair r, this, Nat.pair_unpair]
  ideal bad c x z z' hc := store_pair E true bad c x z z' fun i y => .inl (hc i y)
  inside bad i hi run x s z z' _ _ := once_pair (S' := S.restoring f keeps) (G := fun _ => True) _
    (fun _ => false) bad i run x s
    (fun y _ z z' => store_pair E true bad _ y z z' fun _ e => by cases e; exact .inr ⟨hi, fun _ _ _ => .inl rfl⟩)
    (fun _ => Prog.Calls.none _ _) (fun _ => Leaves.of_forall (fun _ => trivial) _) z z'
  outside bad bad' i hi b run x k y s z z' zs e h1 h2 a := by
    have r0 : run.unpair.2 = 0 := by by_contra c; simp [Fault.restoring, c] at e
    have hr : Nat.pair run.unpair.1 0 = run := by rw [← r0, Nat.pair_unpair]
    refine ⟨.draw S.coins fun c => (runOn i k y c s).bind fun r => .ret (r, z.1, (Store.serve true bad (some i)
      (.put (s, record b)) z.2).2), ?_,
      by rw [once_plain]; simp only [Prog.map_eq, Prog.bind, Prog.bind_assoc], fun _ => all _ fun _ => a.put _ _ hi _⟩
    simp only [Fault.restoring, r0, if_true] at e
    rcases x with c | m | c <;> cases e <;> refine congrArg (Prog.draw _) (funext fun c => ?_)
    · have e1 : record b run.unpair.1 = none := by simp [record, hr, h2 rfl]
      have e2 : (record fun q => (Sum.inl ‹Command τ› : _ ⊕ (S.In ⊕ ℕ)).isLeft ∧ q = run ∨ b q) =
          update (record b) run.unpair.1 (some run) := funext fun k => by
        by_cases c : k = run.unpair.1
        · subst c; simp [record, hr]
        · have : Nat.pair k 0 ≠ run := fun d => c (by rw [← d, Nat.unpair_pair])
          simp [record, c, this]
      simp only [Scheme.restoring, e1, e2, Option.isSome_none, Bool.false_eq_true, if_false]
      exact (serve_lift ((S.restoring f keeps).link bad i) (fun _ _ => rfl) _ _ _).trans
        (by symm; exact (Prog.bind_assoc _ _ _).trans rfl)
    · have e1 : record b run.unpair.1 = some run := by simp [record, hr, h1 trivial rfl]
      have e2 : (record fun q => (Sum.inr (.inl m) : Command τ ⊕ (S.In ⊕ ℕ)).isLeft ∧ q = run ∨ b q) = record b := by simp
      simp only [Scheme.restoring, e1, e2, if_true]
      exact (serve_lift ((S.restoring f keeps).link bad i) (fun _ _ => rfl) _ _ _).trans
        (by symm; exact (Prog.bind_assoc _ _ _).trans rfl)

omit [IsEmpty S.Ask] [Inhabited S.Shared] in
theorem host_steps (F : Fault S S') (C E) (x : Move S') (k : Fault.Held S') : 
    (F.host C E x k).Calls isStep (1 * (isStep x).toNat) := by
  have mv : ∀ {β : Type} (p : Prog O RO β) n, (Fault.moves (S := S) p).Calls isStep n := by
    intro β p n
    induction p with
    | ret a => trivial
    | draw l k ih => exact ih
    | ask x k ih => exact ⟨Nat.zero_le _, ih⟩
  cases x <;> simp only [Fault.host]
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Prog.Calls.ite (Prog.Calls.ite ?_ ?_) trivial
    · cases k.state _
      exacts [trivial, (mv _ _).map]
    · cases F.down _ _
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩]
  · trivial
  · split_ifs
    exacts [(mv _ _).map, trivial]

theorem containment_holds : Containment := fun _ _ _ _ _ _ =>
  ⟨fun _ _ _ x₀ act => Fault.Tame.contained (Near := fun _ z z' => z.2 = z'.2) (Ok := fun _ _ => True) (broken_tame x₀ act),
    fun f keeps => Fault.Tame.contained (Ok := fun _ _ => True) (restoring_tame f keeps), fun t =>
    ⟨Fault.Tame.contained (Near := fun _ _ _ => True) (Ok := fun _ _ => True) (supplied_tame t),
      Fault.Tame.contained (repeating_tame t)⟩,
    fun _ F _ C E _ n h _ => Prog.Calls.map (by simpa using Prog.Calls.serve (host_steps F C E) (h _) _)⟩
end Resets
