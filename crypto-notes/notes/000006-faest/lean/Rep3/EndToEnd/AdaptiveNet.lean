import Rep3.EndToEnd.AdaptiveKeys
/-! The copy of the guessed party and the static instance together behave as the adaptive instance. -/
namespace Faest.Rep3.E2E.Adaptive
open Prog hiding pure bind
variable {α β α' β' σ : Type} {S : Sig}

/-- The two programs toss the same coins. -/
inductive Twins (R : α → β → Prop) : Prog Sig.empty α → Prog Sig.empty β → Prop where
  | pure {a b} : R a b → Twins R (.pure a) (.pure b)
  | unif {n k k'} : (∀ i, Twins R (k i) (k' i)) → Twins R (.unif n k) (.unif n k')

theorem Twins.bind {R : α → β → Prop} {R' : α' → β' → Prop} {p q f g} (h : Twins R p q) (k : ∀ a b, R a b → Twins R' (f a) (g b)) :
    Twins R' (p.bind f) (q.bind g) := by
  induction h with
  | pure r => exact k _ _ r
  | unif _ ih => exact .unif ih

theorem Twins.le {R : α → β → Prop} {p q f g} (h : Twins R p q) (k : ∀ a b, R a b → f a ≤ g b) : p.expect f ≤ q.expect g := by
  induction h with
  | pure r => exact k _ _ r
  | unif _ ih => rw [expect_unif, expect_unif]; exact avg_mono ih

theorem Twins.bits {R : α → β → Prop} {n f g} (k : ∀ x, Twins R (f x) (g x)) : Twins R ((Prog.bits n).bind f) ((Prog.bits n).bind g) :=
  .unif fun _ => k _

theorem update_self (f : Job → α) (j) : update f j (f j) = f := funext fun k => by unfold update; split <;> simp [*]
theorem update_map (F : Job → α → β) (f : Job → α) (j a) :
    update (fun k => F k (f k)) j (F j a) = fun k => F k (update f j a k) := funext fun k => by unfold update; split <;> simp [*]

variable (D : Scenario) (g : Option Party) (owner : Option (Owner D.C)) (κ₁ κ₂ : KeyFn D.C)

theorem step_simulate {S' : Sig} (h : Handler S S' σ) (s c m R) : (step D c m R).simulate h s = (step D c m R).bind fun R => .pure (R, s) := by
  obtain ⟨_, a, _⟩ := m
  cases a <;> simp only [step, bind_eq, pure_eq, simulate_bind, simulate_bits, simulate_pure, bind_assoc', pure_bind']

theorem step_lift {S' : Sig} (h : (q : S.Q) → Prog S' (S.R q)) (c m R) : (step D c m R).lift h = step D c m R := by
  obtain ⟨_, a, _⟩ := m
  cases a <;> simp only [step, bind_eq, pure_eq, lift_bind, lift_bits, lift_pure]

abbrev Whole (C : Ctx) := Memory C × (Job → Net Result)

def staticBox : Move D.C → (Job → Net Result) → Prog Sig.empty (View Result × (Job → Net Result)) := realBoxes (D.corrupting g)

/-- The static game. -/
def stat : Handler (Api D.C) Sig.empty (Whole D.C) := fun q t =>
  (closed D κ₂ g owner (staticBox D g) t.1 t.2 q).bind fun r => .pure (r.1.1, r.1.2, r.2)

def low : Handler (Keyed D.C (Api D.C)) Sig.empty (Whole D.C) := fun q t => (pin κ₁ q).simulate (stat D g owner κ₂) t

def st (runs : Job → Run D.C) (l : List (Batch × Bits)) (V : List (trio D.C).Vote × D.C.Signed) : Whole D.C :=
  (⟨fun job => outputs ((net D g job (runs job)).view g), l, V.1, V.2⟩, fun job => net D g job (runs job))

theorem static_low (q t) : (static q).simulate (low D g owner κ₁ κ₂) t = stat D g owner κ₂ q t :=
  (simulate_ask (low D g owner κ₁ κ₂) (.inl q) t).trans (simulate_ask (stat D g owner κ₂) q t)

theorem staticBox_eq (m : Move D.C) (nets R) (e : nets m.job = net D g m.job R) : staticBox D g m nets =
    (step D g m R).bind fun R => .pure ((net D g m.job R).view g, update nets m.job (net D g m.job R)) := by
  obtain ⟨job, a, pk⟩ := m
  have go {N N' : Net Result} (h : N = N') : (Prog.pure (N.view g, update nets job N) : Prog Sig.empty _) = .pure (N'.view g, update nets job N') := by
    rw [h]
  dsimp only at e
  cases a <;> simp only [staticBox, realBoxes, step, bind_eq, pure_eq, bind_assoc', pure_bind', e]
  case join i d x =>
    refine congrArg _ (funext fun a => congrArg _ (funext fun b => go (congrArg (Net.mk · _) (funext fun j => ?_))))
    by_cases e : j = i
    · subst e
      by_cases c : g = some j
      · simp [net, c]
      · cases h : R.joins j <;> simp [net, c, h]
    · simp [net, e]
  case send => cases g <;> rfl
  case deliver i j =>
    refine go ?_
    unfold Net.deliver
    cases ((net D g job R).sent i j)[((net D g job R).arrived i j).length]? <;> rfl

theorem stat_box (m : Move D.C) (runs l l' V) (f : View Bits → β) :
    (((staticBox D g m (st D g runs l V).2).bind fun r => .pure ((f (shown r.1), moved (st D g runs l V).1 l' m.job r.1), r.2)).bind
      fun r => .pure (r.1.1, r.1.2, r.2)) =
    (step D g m (runs m.job)).bind fun R => .pure (f (shown ((net D g m.job R).view g)), st D g (update runs m.job R) l' V) := by
  rw [staticBox_eq D g m _ (runs m.job) rfl]
  simp only [bind_assoc', pure_bind', st, moved]
  refine congrArg _ (funext fun R => ?_)
  rw [update_map (net D g), update_map fun job R => outputs ((net D g job R).view g)]

def pushed {C : Ctx} (R : Run C) (i j : Party) (x : Bits) : Run C :=
  { R with arrived := fun i' j' => if i' = i ∧ j' = j then R.arrived i j ++ [x] else R.arrived i' j' }

theorem step_deliver (c job i j pk R) : step D (S := S) c ⟨job, .deliver i j, pk⟩ R =
    .pure (((net D c job R).sent i j)[(R.arrived i j).length]?.elim R (pushed R i j)) := by
  simp only [step, Net.deliver, show (net D c job R).arrived = R.arrived from rfl]
  cases ((net D c job R).sent i j)[(R.arrived i j).length]? <;> rfl

theorem low_send {i} (e : g = some i) (job j x runs l V) (k : Prog (Keyed D.C (Api D.C)) β) :
    ((static (.send job j x)).bind fun _ => k).simulate (low D g owner κ₁ κ₂) (st D g runs l V) =
      k.simulate (low D g owner κ₁ κ₂) (st D g (update runs job (pushed (runs job) i j x)) l V) := by
  rw [simulate_bind, static_low]
  refine (congrArg (Prog.bind · _) (stat_box D g { job, action := .send j x } runs l l V id)).trans ?_
  subst e; rfl

theorem low_deliver (job i j runs l V) : (static (.deliver job i j)).simulate (low D g owner κ₁ κ₂) (st D g runs l V) =
    let R := ((net D g job (runs job)).sent i j)[((runs job).arrived i j).length]?.elim (runs job) (pushed (runs job) i j)
    .pure (shown ((net D g job R).view g), st D g (update runs job R) l V) := by
  rw [static_low]
  refine (stat_box D g { job, action := .deliver i j } runs l l V id).trans ?_
  rw [step_deliver]; rfl

theorem low_look (job runs l V) : (look job).simulate (low D g owner κ₁ κ₂) (st D g runs l V) =
    .pure (shown ((net D g job (runs job)).view g), st D g runs l V) := by
  refine (low_deliver D g owner κ₁ κ₂ job 0 0 runs l V).trans ?_
  simp only [show (net D g job (runs job)).sent 0 0 = [] from rfl, List.getElem?_nil, Option.elim_none, update_self]

structure Own {C : Ctx} (R W : Run C) : Prop where
  joins : ∀ i, g = some i → W.joins i = R.joins i
  arrived : ∀ i j, g = some i ∨ g = some j → W.arrived i j = R.arrived i j

def blind (i : Party) (r : Result) : Result := if g = some i then r else (r.1, [])

variable {D g} {c : Option Party} {R W : Run D.C}

theorem Own.push (h : Own g R W) (i j x) : Own g (pushed R i j x) (pushed W i j x) :=
  ⟨h.joins, fun a b e => by have := h.arrived a b e; simp only [pushed]; grind⟩

theorem Own.trace (h : Own g R W) {i} (e : g = some i) (c job) : (net D c job W).trace i = (net D c job R).trace i := by
  simp only [Net.trace, net, h.joins i e, h.arrived _ i (.inr e)]

theorem honest (hc : c = none ∨ c = g) {i} (e : g ≠ some i) : c ≠ some i := by rcases hc with rfl | rfl <;> simp [*]

theorem trace_other (hc : c = none ∨ c = g) {i} (e : g ≠ some i) (job R) : (net D g job R).trace i = (net D c job R).trace i := by
  simp only [Net.trace, net, ite_eq_right e, ite_eq_right (honest hc e)]

theorem sent_congr {N N' : Net α} {i} (h : N.trace i = N'.trace i) (j) : N.sent i j = N'.sent i j := by simp only [Net.sent, h]

theorem splice_eq (hc : c = none ∨ c = g) (h : Own g R W) (job) :
    shown ((net D c job R).view c) = shown (splice g c ((net D c job W).view c) (shown ((net D g job R).view g))) ∧
    ∀ i, outputs (splice g c ((net D c job W).view c) (shown ((net D g job R).view g))) i =
      (outputs ((net D c job R).view c) i).map (blind g i) := by
  simp only [shown, splice, outputs, Net.view, View.mk.injEq]
  refine ⟨⟨funext fun i => funext fun j => ?_, funext fun i => ?_⟩, fun i => ?_⟩ <;> by_cases e : g = some i
  · rw [ite_eq_left e, sent_congr (h.trace e c job)]
  · rw [ite_eq_right e, sent_congr (trace_other hc e job R)]
    by_cases d : g = some j
    · rw [ite_eq_left d]
    · simp [d, honest hc d]
  · rw [ite_eq_left e, h.trace e]
  · rw [ite_eq_right e, trace_other hc e]; cases ((net D c job R).trace i).status <;> rfl
  · rw [ite_eq_left e, h.trace e]; cases ((net D c job R).trace i).status <;> simp [blind, e]
  · rw [ite_eq_right e, trace_other hc e]; cases ((net D c job R).trace i).status <;> simp [blind, e]

variable (D g c) in
/-- The move `(a, pk)` of the adaptive game is matched by the move `(a', pk')` of the copy. -/
def Relays (runs : Job → Run D.C) (W : Run D.C) (l l' : List (Batch × Bits)) (V : List (trio D.C).Vote × D.C.Signed) (job : Job)
    (a : Action) (pk : PK D.C.P) (a' : Action) (pk' : PK D.C.P) : Prop :=
  Twins (fun R y => Own g R y.1 ∧ y.2 = st D g (update runs job R) l' V) (step D c ⟨job, a, pk⟩ (runs job))
    ((relay D g c ⟨job, a', pk'⟩ W).simulate (low D g owner κ₁ κ₂) (st D g runs l V))

variable {runs : Job → Run D.C} {job : Job} {l l' : List (Batch × Bits)} {V : List (trio D.C).Vote × D.C.Signed}

theorem relays_send (hc : c = none ∨ c = g) (h : Own g (runs job) W) (j x pk) :
    Relays D g owner κ₁ κ₂ c runs W l l V job (.send j x) pk (.send j x) pk := by
  cases c with
  | none => exact Twins.pure ⟨h, congrArg (st D g · l V) (update_self runs job).symm⟩
  | some i =>
    simp only [Relays, relay, Option.isSome_some, ite_true]
    rw [low_send D g owner κ₁ κ₂ (hc.resolve_left nofun).symm]
    exact Twins.pure ⟨h.push i j x, rfl⟩

theorem relays_deliver (hc : c = none ∨ c = g) (h : Own g (runs job) W) (i j pk) :
    Relays D g owner κ₁ κ₂ c runs W l l V job (.deliver i j) pk (.deliver i j) pk := by
  simp only [Relays, relay, step_deliver]
  split
  next e =>
    rw [sent_congr (h.trace e c job), h.arrived i j (.inl e)]
    cases ((net D c job (runs job)).sent i j)[((runs job).arrived i j).length]? with
    | none => exact Twins.pure ⟨h, congrArg (st D g · l V) (update_self runs job).symm⟩
    | some x =>
      simp only [Option.elim_some]
      rw [low_send D g owner κ₁ κ₂ e]
      exact Twins.pure ⟨h.push i j x, rfl⟩
  next e =>
    rw [simulate_bind, low_look, pure_bind', simulate_bind, low_deliver, ← sent_congr (trace_other hc e job _)]
    refine Twins.pure ⟨?_, rfl⟩
    show Own g _ (Option.elim (if g = some j then _ else _ : List Bits)[(W.arrived i j).length]? W (pushed W i j))
    by_cases d : g = some j
    · rw [ite_eq_left d, h.arrived i j (.inr d)]
      cases ((net D g job (runs job)).sent i j)[((runs job).arrived i j).length]?
      · exact h
      · exact h.push ..
    · have (x y : Option Bits) : Own g (x.elim (runs job) (pushed (runs job) i j)) (y.elim W (pushed W i j)) := by
        cases x <;> cases y <;> refine ⟨h.joins, fun a b k => ?_⟩ <;> have := h.arrived a b k <;> simp only [Option.elim, pushed] <;> grind
      exact this _ _

theorem relays_own (h : Own g (runs job) W) {i} (e : g = some i) (d x pk) :
    Relays D g owner κ₁ κ₂ c runs W l l V job (.join i d x) pk (.join i d x) pk := by
  simp only [Relays, relay, ite_eq_left e, step_simulate]
  simp only [step, bind_eq, pure_eq, bind_assoc', pure_bind']
  refine .bits fun a => .bits fun b => .pure ⟨⟨fun j k => by simp only [h.joins i e, h.joins j k], h.arrived⟩, ?_⟩
  have this (y k) : net D g k (update runs job { runs job with joins := fun j => if j = i then y else (runs job).joins j } k) = net D g k (runs k) := by
    unfold update; split
    next q => subst q; exact congrArg (Net.mk · _) (funext fun j => by by_cases q : j = i <;> simp [q, e])
    next => rfl
  simp only [st, this]

theorem relays_other (h : Own g (runs job) W) {i} (e : g ≠ some i) (d x' pk') {x}
    (ho : offer D κ₂ g owner (st D g runs l V).1 i job = some x) (hl : allowed D l i job = some l') :
    Relays D g owner κ₁ κ₂ c runs W l l' V job (.join i d x.2) x.1 (.join i d x') pk' := by
  have := stat_box D g ⟨job, .join i d x.2, x.1⟩ runs l l' V some
  have k : stat D g owner κ₂ (.join job i d) (st D g runs l V) = _ := Eq.trans (by
    simp only [stat, closed, ho, show (st D g runs l V).1.started = l from rfl, hl, Option.elim_some]) this
  simp only [Relays, relay, ite_eq_right e]
  rw [simulate_bind, static_low, k]
  simp only [step, bind_eq, pure_eq, bind_assoc', pure_bind', simulate_pure]
  exact .bits fun a => .bits fun b => .pure ⟨⟨fun j k => (h.joins j k).trans (ite_eq_right fun q : j = i => e (q ▸ k)).symm, h.arrived⟩, rfl⟩

end Faest.Rep3.E2E.Adaptive
