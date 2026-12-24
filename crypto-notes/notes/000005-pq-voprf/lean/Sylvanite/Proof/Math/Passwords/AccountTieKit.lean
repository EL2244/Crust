import Sylvanite.Proof.Math.Passwords.AccountDefs
import Sylvanite.Proof.Math.Passwords.WebTieServe
/-! Couplings of the accounts' machine with the layer over `mild`, up to `Rear.bad`. -/
namespace Sylvanite.Pw.Account
open Final Harden Web
open Sylvanite.Comp hiding pure

variable {K St SK τ α β γ δ : Type}
variable (h : ∀ q : Call K St SK, τ → PMF (q.Ans × τ)) (shape : Bytes → Option Shape) (b : Bool)

def Rear.step (q : More) (s : Rear K St) : Hon K St SK (q.Ans × Rear K St) := (mild shape b).step q s

/-- Related results and equal states of the handler, unless the game is bad. -/
def Cp (c : Hon K St SK α) (c' : Hon K St SK (β × Rear K St)) (Φ : α → β × Rear K St → Prop) : Prop :=
  ∀ t, Lift (fun o o' => o'.1.2.bad shape ∨ Φ o.1 o'.1 ∧ o.2 = o'.2) 0 (c.run h t) (c'.run h t)

/-- The states of both sides. -/
structure Both (K St : Type) where
  d : Desk
  l : Desk × Table
  s : Rear K St

/-- The desks agree but for the records. -/
def Both.desk (z : Both K St) : Prop := z.l.1 = { z.d with records := z.l.1.records }

def Lay.on (x : Lay β) (z : Both K St) : Hon K St SK ((Except Why β × Desk × Table) × Rear K St) :=
  (x.run z.l).sim (Rear.step shape b) z.s

/-- From `z`, the results and states are related by `Φ`, unless the game is bad. -/
def Jg (z : Both K St) (p : Act K St SK α) (x : Lay β) (Φ : Except Why α → Except Why β → Both K St → Prop) : Prop :=
  Cp h shape (p.run z.d) (x.on shape b z) fun o o' => ¬ o'.2.bad shape → Φ o.1 o'.1.1 ⟨o.2, o'.1.2, o'.2⟩

/-- Both fail alike with `E`, or succeed with `Q`. -/
def Alike (Q : α → β → Both K St → Prop) (E : Why → Both K St → Prop) : Except Why α → Except Why β → Both K St → Prop
  | .ok a, .ok a', z => Q a a' z
  | .error e, .error e', z => e = e' ∧ E e z
  | _, _, _ => False

abbrev J (z : Both K St) (p : Act K St SK α) (x : Lay β) (Q : α → β → Both K St → Prop) (E : Why → Both K St → Prop) : Prop :=
  Jg h shape b z p x (Alike Q E)

variable {h shape b}

theorem bad_raw (q s) (x : Rear.bad shape s) : Sure h (Rear.draw (SK := SK) s >>= Rear.act shape b q) (·.2.bad shape) := by
  have g (q : Rogue) (s : Shop K St) : Sure h (s.step shape q) fun o => s.log <:+ o.2.log := by
    cases q <;> simp only [Shop.step, Shop.begin]
    case finish =>
      split
      · exact .pure List.suffix_rfl
      · exact .map fun _ _ _ => List.suffix_append ..
      · refine .map fun _ o _ => ?_
        rcases o with ⟨_ | _, _⟩
        exacts [List.suffix_rfl, List.suffix_cons ..]
    all_goals exact .map fun _ _ _ => List.suffix_rfl
  have k (q : Blind) (s : Back K St) : Sure h (Back.step (SK := SK) shape b q s)
      fun o => s.shop.log <:+ o.2.shop.log ∧ s.stored <+: o.2.stored := by
    have bg (q c v e hh) (s : Back K St) : Sure h (Back.begin (SK := SK) shape s q c v e hh)
        fun o => s.shop.log <:+ o.2.shop.log ∧ s.stored <+: o.2.stored := .map ((g _ _).mono fun _ x => ⟨x, List.prefix_rfl⟩)
    have z : Sure h (Pure.pure (.error .malformed, s) : Hon K St SK (Except Err Bytes × Back K St))
        fun o => s.shop.log <:+ o.2.shop.log ∧ s.stored <+: o.2.stored := .pure ⟨List.suffix_rfl, List.prefix_rfl⟩
    rcases q with _ | _ | ⟨_, _ | _, _⟩ | _ | _ <;> simp only [Back.step]
    · exact .map ((g _ _).mono fun _ x => ⟨x, List.prefix_rfl⟩)
    · split; exacts [z, bg _ _ _ _ _ _]
    · split
      · split; exacts [z, bg _ _ _ _ _ _]
      · exact z
    · split; exacts [z, bg _ _ _ _ _ _]
    · rename_i i; cases s.opened[i]?; exacts [z, bg (.rekey · i) _ _ true (fun _ => rfl) s]
    · refine .map ((g _ _).mono fun o x => ?_)
      split <;> simp [x]
  have m {s s' : Rear K St} (x : s.bad shape)
      (y : s.back.shop.log <:+ s'.back.shop.log ∧ s.back.stored <+: s'.back.stored) : s'.bad shape := by
    simp only [Rear.bad, binding, rogue, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at x ⊢
    refine x.imp ?_ fun x n => x (n.sublist (y.2.sublist.map _))
    rintro ⟨l, a, c⟩
    exact ⟨l, y.1.subset a, c.imp_right fun ⟨l', a, c⟩ => ⟨l', y.1.subset a, c⟩⟩
  have d : Sure h (Rear.draw (SK := SK) s) (·.bad shape) := by
    unfold Rear.draw; split
    exacts [.pure x, .map (Sure.triv _ |>.mono fun _ _ => x)]
  refine d.bind fun s x => ?_
  have bg (q c v e hh) : Sure h (Back.begin (SK := SK) shape s.back q c v e hh)
      fun o => s.back.shop.log <:+ o.2.shop.log ∧ s.back.stored <+: o.2.stored :=
    .map ((g _ _).mono fun _ x => ⟨x, List.prefix_rfl⟩)
  rcases q with _ | (_ | _ | _ | _ | _) | ⟨_, i, _⟩ | ⟨_, i, _⟩ | ⟨_, i⟩ <;> simp only [Rear.act]
  · exact .pure x
  · exact .map ((k _ _).mono fun _ y => m x y)
  · exact .map ((k _ _).mono fun _ y => m x y)
  · exact .map ((k _ _).mono fun _ y => m x y)
  · exact .pure x
  · exact .map ((k _ _).mono fun _ y => m x y)
  rotate_right
  · cases s.got.lookup i
    exacts [.pure x, .map ((k _ _).mono fun _ y => m x y)]
  all_goals
    cases s.back.stored[i]?
    · exact .pure x
    first
      | exact .map ((bg _ _ _ _ _).mono fun _ y => m x y)
      | exact .map (.map ((Sure.triv _).mono fun _ _ => m x ⟨List.suffix_rfl, List.prefix_rfl⟩))

theorem bad_step (q s) (x : Rear.bad shape s) : Sure h (Rear.step (SK := SK) shape b q s) (·.2.bad shape) :=
  .map (bad_raw _ s x)

theorem bad_sim (c : Comp More More.Ans α) (s) (x : Rear.bad shape s) :
    Sure h (c.sim (Rear.step (SK := SK) shape b) s) (·.2.bad shape) := by
  induction c generalizing s with
  | pure => exact .pure x
  | query q k ih => exact (bad_step q s x).bind fun o => ih _ _
  | sample p k ih =>
    intro t o ho
    obtain ⟨a, -, ho⟩ := (PMF.mem_support_bind_iff ..).1 ho
    exact ih a s x t o ho

namespace Cp
variable {c : Hon K St SK α} {c' : Hon K St SK (β × Rear K St)} {Φ : α → β × Rear K St → Prop}
theorem mono {Ψ} (x : Cp h shape c c' Φ) (y : ∀ a a', ¬ a'.2.bad shape → Φ a a' → Ψ a a') : Cp h shape c c' Ψ := fun t =>
  (x t).mono (fun _ o' z => (em (o'.1.2.bad shape)).elim .inl fun n => .inr ((z.resolve_left n).imp_left (y _ _ n))) le_rfl
theorem pure {a a'} (x : Φ a a') : Cp h shape (pure a) (pure a') Φ := fun _ => Lift.pure (.inr ⟨x, rfl⟩)
theorem bind {f : α → Hon K St SK γ} {f' : β × Rear K St → Hon K St SK (δ × Rear K St)} {Ψ} (x : Cp h shape c c' Φ)
    (y : ∀ a a', ¬ a'.2.bad shape → Φ a a' → Cp h shape (f a) (f' a') Ψ)
    (z : ∀ a', a'.2.bad shape → Sure h (f' a') (·.2.bad shape)) : Cp h shape (c >>= f) (c' >>= f') Ψ := fun t => by
  rw [run_bind, run_bind]
  refine Final.Lift.bind0 (x t) fun o _ o' w => ?_
  by_cases n : o'.1.2.bad shape
  · exact Lift.of_forall fun _ _ u hu => .inl (z _ n _ u hu)
  · obtain ⟨w, e⟩ := w.resolve_left n
    rw [e]; exact y _ _ n w _
theorem map {f : α → γ} {f' : β × Rear K St → δ × Rear K St} {Ψ} (x : Cp h shape c c' Φ)
    (y : ∀ a a', ¬ a'.2.bad shape → Φ a a' → Ψ (f a) (f' a')) (z : ∀ a', (f' a').2 = a'.2) :
    Cp h shape (f <$> c) (f' <$> c') Ψ :=
  x.bind (fun _ _ n w => .pure (y _ _ n w)) fun _ n => .pure (by rw [z]; exact n)
/-- Both sides run one program. -/
theorem same {c : Hon K St SK γ} {P} (x : Sure h c P) {f : γ → α} {f' : γ → β × Rear K St}
    (y : ∀ a, P a → Φ (f a) (f' a)) : Cp h shape (f <$> c) (f' <$> c) Φ := fun t => by
  rw [run_map, run_map]
  exact Lift.of_map _ _ _ fun o ho => .inr ⟨y _ (x t o ho), rfl⟩
theorem left {c₀ : Hon K St SK α} (e : ∀ t, c₀.run h t = c.run h t) (x : Cp h shape c c' Φ) : Cp h shape c₀ c' Φ :=
  fun t => e t ▸ x t
theorem both {c : Hon K St SK γ} {P} (x : Sure h c P) {f : γ → Hon K St SK α} {f' : γ → Hon K St SK (β × Rear K St)}
    (y : ∀ a, P a → Cp h shape (f a) (f' a) Φ) : Cp h shape (c >>= f) (c >>= f') Φ := fun t => by
  rw [run_bind, run_bind]
  exact Lift.bind_same _ fun o ho => y _ (x t o ho) _
end Cp

namespace Jg
variable {z : Both K St} {p : Act K St SK α} {x : Lay β} {Φ : Except Why α → Except Why β → Both K St → Prop}
theorem mono {Ψ} (j : Jg h shape b z p x Φ) (q : ∀ a a' z, ¬ z.s.bad shape → Φ a a' z → Ψ a a' z) : Jg h shape b z p x Ψ :=
  Cp.mono j fun _ _ _ w n => q _ _ _ n (w n)
theorem mk {r r'} (q : Φ r r' z) : Jg h shape b z (ExceptT.mk (Pure.pure r)) (ExceptT.mk (Pure.pure r')) Φ := Cp.pure fun _ => q
theorem cases {k : Except Why α → Act K St SK γ} {k' : Except Why β → Lay δ} {Ψ} (j : Jg h shape b z p x Φ)
    (q : ∀ a a' z, ¬ z.s.bad shape → Φ a a' z → Jg h shape b z (k a) (k' a') Ψ) :
    Jg h shape b z (ExceptT.lift p.run >>= k) (ExceptT.lift x.run >>= k') Ψ := by
  have l : (ExceptT.lift p.run >>= k : Act K St SK γ).run z.d = p.run z.d >>= fun o => (k o.1).run o.2 := by
    simp only [ExceptT.run_bind_lift]; rfl
  have r : Lay.on (SK := SK) shape b (ExceptT.lift x.run >>= k') z =
      x.on shape b z >>= fun o => (k' o.1.1).on shape b ⟨z.d, o.1.2, o.2⟩ := by
    simp only [Lay.on, ExceptT.run_bind_lift]; exact sim_bind ..
  rw [Jg, l, r]
  exact Cp.bind j (fun o o' n w => q _ _ ⟨_, _, _⟩ n (w n)) fun _ n => bad_sim _ _ n
/-- Both sides go on from results that may differ in kind. -/
theorem bind {k : α → Act K St SK γ} {k' : β → Lay δ} {Ψ} (j : Jg h shape b z p x Φ)
    (q : ∀ a a' z, ¬ z.s.bad shape → Φ a a' z → Jg h shape b z (match a with | .ok a => k a | .error e => MonadExcept.throw e)
      (match a' with | .ok a => k' a | .error e => MonadExcept.throw e) Ψ) : Jg h shape b z (p >>= k) (x >>= k') Ψ := by
  rw [Web.J.as_cases, Web.J.as_cases x]
  refine j.cases fun a a' z n y => ?_
  have := q a a' z n y
  cases a <;> cases a' <;> exact this
theorem get {k : Desk × Table → Lay β} (y : Jg h shape b z p (k z.l) Φ) : Jg h shape b z p (MonadState.get >>= k) Φ := y
end Jg

namespace J
variable {z : Both K St} {p : Act K St SK α} {x : Lay β} {Q : α → β → Both K St → Prop} {E : Why → Both K St → Prop}
theorem mono {Q' E'} (j : J h shape b z p x Q E) (q : ∀ a a' z, ¬ z.s.bad shape → Q a a' z → Q' a a' z)
    (e : ∀ w z, ¬ z.s.bad shape → E w z → E' w z) : J h shape b z p x Q' E' :=
  Jg.mono j fun a a' _ n => by
    cases a <;> cases a'
    exacts [And.imp_right (e _ _ n), id, id, q _ _ _ n]
theorem pure {a a'} (q : Q a a' z) : J h shape b z (pure a) (pure a') Q E := Cp.pure fun _ => q
theorem throw {w} (e : E w z) : J h shape b z (throw w) (throw w) Q E := Cp.pure fun _ => ⟨rfl, e⟩
/-- The rest may relate its results in any way. -/
theorem next {k : α → Act K St SK γ} {k' : β → Lay δ} {Ψ} (j : J h shape b z p x Q E)
    (q : ∀ a a' z, ¬ z.s.bad shape → Q a a' z → Jg h shape b z (k a) (k' a') Ψ)
    (e : ∀ w z, ¬ z.s.bad shape → E w z → Ψ (.error w) (.error w) z) : Jg h shape b z (p >>= k) (x >>= k') Ψ :=
  Jg.bind j fun a a' z n y => by
    cases a <;> cases a'
    · obtain ⟨rfl, y⟩ := y; exact Cp.pure fun _ => e _ _ n y
    exacts [y.elim, y.elim, q _ _ _ n y]
theorem bind {k : α → Act K St SK γ} {k' : β → Lay δ} {Q'} (j : J h shape b z p x Q E)
    (q : ∀ a a' z, ¬ z.s.bad shape → Q a a' z → J h shape b z (k a) (k' a') Q' E) :
    J h shape b z (p >>= k) (x >>= k') Q' E := j.next q fun _ _ _ y => ⟨rfl, y⟩
end J

variable {z : Both K St}

/-- Only the desks have changed: the first outside the store's part, and the second still agrees with it but for
the records. -/
abbrev Both.Calm (z z' : Both K St) : Prop :=
  z'.desk ∧ z'.s = z.s ∧ z'.l.2 = z.l.2 ∧ z'.d.records = z.d.records ∧ z'.d.stored = z.d.stored ∧ z'.d.get = z.d.get ∧
    z'.d.swap = z.d.swap

/-- A step on the ledger that leaves the store's part of the desk. -/
structure Ledgy (p : ∀ {K St SK}, Act K St SK α) : Prop where
  desky : Desky @p
  keeps : ∀ d o, (p (K := Unit) (St := Unit) (SK := Unit)).run d = pure o → o.2.stored = d.stored ∧ o.2.get = d.get ∧ o.2.swap = d.swap

namespace Ledgy
theorem read : Ledgy read := ⟨.read, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
theorem write (x) : Ledgy (write x) := ⟨.write x, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
theorem charged (x) : Ledgy (charged x) := ⟨.charged x, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
theorem pure (a : α) : Ledgy (pure a) := ⟨.pure a, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
theorem fail (e) : Ledgy (α := α) (Web.fail e) := ⟨.fail e, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
theorem host : Ledgy (α := α) (throw none) :=
  ⟨⟨fun d => (.error none, d), fun _ _ _ _ => rfl, fun _ _ => rfl⟩, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
theorem bind {p : ∀ {K St SK}, Act K St SK α} {k : α → ∀ {K St SK}, Act K St SK β} (x : Ledgy @p) (y : ∀ a, Ledgy (@k a)) :
    Ledgy (p >>= fun a => k a) := ⟨x.1.bind fun a => (y a).1, fun d o e => by
  obtain ⟨f, e₁, -⟩ := x.1
  have k₁ := x.2 d _ (e₁ ..)
  change (p.run d >>= _) = _ at e
  rw [e₁] at e
  rcases g : f d with ⟨_ | a, d'⟩ <;> rw [g] at e k₁
  · cases e; exact k₁
  · have := (y a).2 d' o e
    exact ⟨this.1.trans k₁.1, this.2.1.trans k₁.2.1, this.2.2.trans k₁.2.2⟩⟩
theorem ready : Ledgy ready := bind read fun _ => bind (charged _) fun r => bind (write _) fun _ => by
  cases r; exacts [fail _, pure _]
theorem back : Ledgy (do Web.write ((← Web.read) - (← get).rate.every)) :=
  bind read fun a => ⟨Desky.every fun _ => .write _, by rintro _ _ ⟨⟩; exact ⟨rfl, rfl, rfl⟩⟩
theorem heard (r) : Ledgy (heard r) := by
  rcases r with (_ | _ | _ | _ | _ | _ | _ | _ | _) | a
  case ok => by_cases c : a.length < 2 ^ 23 <;> simp only [Account.heard, c, if_true, if_false]; exacts [pure a, host]
  all_goals first | exact host | exact fail _

theorem J {p : ∀ {K St SK}, Act K St SK α} (x : Ledgy @p) (hd : z.desk) :
    J h shape b z p (onDesk @p) (fun a a' z' => a = a' ∧ z.Calm z') fun _ => z.Calm := by
  obtain ⟨⟨f, e, l⟩, kp⟩ := x
  have r : Lay.on (SK := SK) shape b (onDesk @p) z = Pure.pure (((f z.l.1).1, (f z.l.1).2, z.l.2), z.s) := by
    simp only [Lay.on, ExceptT.run, StateT.run, onDesk]
    rw [show (p (K := Unit) (St := Unit) (SK := Unit)) z.l.1 = _ from e ..]; rfl
  have k : (f z.d).2.records = z.d.records := (congrArg (·.2.records) (l z.d z.d.records) :)
  have k' := kp z.d _ (e ..)
  have g : f z.l.1 = _ := (congrArg f hd).trans (l ..)
  rw [Account.J, Jg, e, r, g]
  refine Cp.pure fun _ => ?_
  rcases g : f z.d with ⟨_ | _, d⟩ <;> rw [g] at k k' <;> exact ⟨rfl, rfl, rfl, rfl, k, k'⟩
end Ledgy

/-- The ledger around a step. `P` holds before it and `Φ` after it; neither looks at the ledger. -/
theorem guarded_J {p : Party K St SK α} {x : Lay β} {P : Both K St → Prop} {Φ : Except Why α → Except Why β → Both K St → Prop}
    (hP : ∀ z z', P z → z.Calm z' → P z') (hΦ : ∀ a a' z z', Φ a a' z → z.Calm z' → Φ a a' z')
    (pe : ∀ w z, P z → Φ (.error w) (.error w) z) (dP : ∀ z, P z → z.desk)
    (dΦ : ∀ a a' z, Φ a a' z → z.desk ∧ (a = .error (some .badServer) ↔ a' = .error (some .badServer)))
    (j : ∀ z, P z → Jg h shape b z (party p) x Φ) (hz : P z) : Jg h shape b z (guarded p) (guardedL x) Φ := by
  have step {γ} {q : ∀ {K St SK}, Act K St SK γ} (y : Ledgy @q) {z} (hz : P z) :
      J h shape b z q (onDesk @q) (fun a a' z' => a = a' ∧ P z') fun _ => P :=
    (y.J (dP _ hz)).mono (fun _ _ _ _ c => ⟨c.1, hP _ _ hz c.2⟩) fun _ _ _ c => hP _ _ hz c
  have back {z a a'} (y : Φ a a' z) : Jg h shape b z
      (discard (ExceptT.lift (do write ((← read) - (← get).rate.every) : Act K St SK Unit).run) >>= fun _ => ExceptT.mk (pure a))
      (discard (ExceptT.lift (onDesk (do write ((← read) - (← get).rate.every))).run) >>= fun _ => ExceptT.mk (pure a')) Φ := by
    simp only [discard, map_const, Function.comp, bind_map_left]
    refine Jg.cases (Ledgy.back.J (dΦ _ _ _ y).1) fun r r' _ _ c => .mk (hΦ _ _ _ _ y ?_)
    cases r <;> cases r'
    exacts [c.2, c.elim, c.elim, c.2]
  refine (step .read hz).next ?_ fun _ _ _ => pe _ _
  rintro old _ z - ⟨rfl, hz⟩
  refine (step (.charged old) hz).next ?_ fun _ _ _ => pe _ _
  rintro (e | new) _ z - ⟨rfl, hz⟩
  · exact (step (.write old) hz).next (fun _ _ _ _ c => Cp.pure fun _ => pe _ _ c.2) fun _ _ _ => pe _ _
  refine (step (.write _) hz).next (fun _ _ z _ c => (j z c.2).cases fun a a' z _ q => ?_) fun _ _ _ => pe _ _
  by_cases e : a = .error (some .badServer)
  · obtain rfl := (dΦ _ _ _ q).2.1 e
    subst e; exact .mk q
  · have e' := mt (dΦ _ _ _ q).2.2 e
    have := back q
    rcases a with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;> rcases a' with (_ | _ | _ | _ | _ | _ | _ | _ | _) | _ <;>
      first | exact this | exact absurd rfl e | exact absurd rfl e'

end Sylvanite.Pw.Account
