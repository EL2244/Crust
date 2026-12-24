import Shamir.EndToEnd.AdaptiveKeys
import Shamir.EndToEnd.Record
/-! The copy of the guessed members and the static instance together behave as the adaptive instance. -/
namespace Faest.Shamir.E2E.Adaptive
open Prog hiding pure bind
open Rep3 (Output withHash)
open Rep3.E2E.Adaptive (Twins)
variable {α β σ : Type} {S : Sig}

theorem twins_self (p : Prog Sig.empty α) : Twins (· = ·) p p := by
  induction p with
  | pure => exact .pure rfl
  | unif _ _ ih => exact .unif ih
  | query q => exact nomatch q

theorem twins_draw {γ} {R : α → β → Prop} (p : Prog Sig.empty γ) {f g} (k : ∀ x, Twins R (f x) (g x)) : Twins R (p.bind f) (p.bind g) :=
  (twins_self p).bind fun a _ e => e ▸ k a

theorem update_self {G} (f : Job G → α) (j) : update f j (f j) = f := funext fun k => by unfold update; split <;> simp [*]
theorem update_map {G} (F : Job G → α → β) (f : Job G → α) (j a) :
    update (fun k => F k (f k)) j (F j a) = fun k => F k (update f j a k) := funext fun k => by unfold update; split <;> simp [*]

theorem lift_drawStrings {S' : Sig} (h : (q : S.Q) → Prog S' (S.R q)) {n} (ids : List (StreamId n)) :
    (drawStrings ids).lift h = drawStrings ids := by
  simp only [drawStrings, bind_eq, pure_eq, lift_bind, lift_mapList, lift_bits, lift_pure]

variable (D : Scenario) (g : List D.G.Party) (owner : Option (Owner D.G)) (κ₁ κ₂ : KeyFn D.G)

theorem step_simulate {S' : Sig} (h : Handler S S' σ) (s c m R) : (step D c m R).simulate h s = (step D c m R).bind fun R => .pure (R, s) := by
  obtain ⟨_, a, _⟩ := m
  cases a <;> simp only [step, bind_eq, pure_eq, simulate_bind, Fixed.simulate_drawStrings, simulate_pure, bind_assoc', pure_bind']

theorem step_lift {S' : Sig} (h : (q : S.Q) → Prog S' (S.R q)) (c m R) : (step D c m R).lift h = step D c m R := by
  obtain ⟨_, a, _⟩ := m
  cases a <;> simp only [step, bind_eq, pure_eq, lift_bind, lift_drawStrings, lift_pure]

abbrev Whole (G : Group) := Memory G × (Job G → Net G.n Output)

def staticBox : Move D.G → (Job D.G → Net D.G.n Output) → Prog Sig.empty (View D.G.n Output × (Job D.G → Net D.G.n Output)) :=
  realBoxes (D.corrupting g)

/-- The static game. -/
def stat : Handler (Api D.G) Sig.empty (Whole D.G) := fun q t =>
  (closed D κ₂ g owner (staticBox D g) t.1 t.2 q).bind fun r => .pure (r.1.1, r.1.2, r.2)

def low : Handler (Keyed D.G (Api D.G)) Sig.empty (Whole D.G) := fun q t => (pin κ₁ q).simulate (stat D g owner κ₂) t

def st (runs : Job D.G → Run D.G) (l : List (Batch D.G × Bits)) (V : List D.G.Vote × D.C.Signed) : Whole D.G :=
  (⟨fun job => outputs (view D g job (runs job)), l, V.1, V.2⟩, fun job => net D g job (runs job))

theorem static_low (q t) : (static q).simulate (low D g owner κ₁ κ₂) t = stat D g owner κ₂ q t :=
  (simulate_ask (low D g owner κ₁ κ₂) (.inl q) t).trans (simulate_ask (stat D g owner κ₂) q t)

theorem staticBox_eq (m : Move D.G) (nets R) (e : nets m.job = net D g m.job R) : staticBox D g m nets =
    (step D g m R).bind fun R => .pure (view D g m.job R, update nets m.job (net D g m.job R)) := by
  obtain ⟨job, a, pk⟩ := m
  have go {N N' : Net D.G.n Output} (h : N = N') : (Prog.pure (N.view (· ∈ g), update nets job N) : Prog Sig.empty _) =
      .pure (N'.view (· ∈ g), update nets job N') := by rw [h]
  dsimp only at e
  cases a <;> simp only [staticBox, realBoxes, step, bind_eq, pure_eq, bind_assoc', pure_bind', e]
  case join i d x =>
    refine congrArg _ (funext fun a => go (congrArg (Net.mk · _) (funext fun j => ?_)))
    by_cases e : j = i
    · subst e
      by_cases c : j ∈ g
      · simp [net, c, Scenario.corrupted]
      · cases h : R.joins j <;> simp [net, c, h, Scenario.corrupted]
    · simp [net, e]
  case send c j x =>
    refine go ?_
    by_cases h : c ∈ g <;> simp only [Net.act, Scenario.corrupted, h, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> rfl
  case deliver i j =>
    refine go ?_
    simp only [Net.act, show (net D g job R).arrived = R.arrived from rfl]
    cases (((net D g job R).trace i).sent j)[(R.arrived i j).length]? <;> rfl

theorem stat_box (m : Move D.G) (runs l l' V) (f : View D.G.n Bits → β) :
    (((staticBox D g m (st D g runs l V).2).bind fun r => .pure ((f (shown r.1), moved (st D g runs l V).1 l' m.job r.1), r.2)).bind
      fun r => .pure (r.1.1, r.1.2, r.2)) =
    (step D g m (runs m.job)).bind fun R => .pure (f (shown (view D g m.job R)), st D g (update runs m.job R) l' V) := by
  rw [staticBox_eq D g m _ (runs m.job) rfl]
  simp only [bind_assoc', pure_bind', st, moved]
  refine congrArg _ (funext fun R => ?_)
  rw [update_map (net D g), update_map fun job R => outputs (view D g job R)]

theorem low_send {i} (e : i ∈ g) (job j x runs l V) (k : Prog (Keyed D.G (Api D.G)) β) :
    ((static (.send job i j x)).bind fun _ => k).simulate (low D g owner κ₁ κ₂) (st D g runs l V) =
      k.simulate (low D g owner κ₁ κ₂) (st D g (update runs job ((runs job).push i j x)) l V) := by
  rw [simulate_bind, static_low]
  refine (congrArg (Prog.bind · _) (stat_box D g { job, action := .send i j x } runs l l V id)).trans ?_
  simp only [step, ite_eq_left e]; rfl

theorem low_deliver (job i j runs l V) : (static (.deliver job i j)).simulate (low D g owner κ₁ κ₂) (st D g runs l V) =
    let R := (((net D g job (runs job)).trace i).sent j)[((runs job).arrived i j).length]?.elim (runs job) ((runs job).push i j)
    .pure (shown (view D g job R), st D g (update runs job R) l V) := by
  rw [static_low]
  exact stat_box D g { job, action := .deliver i j } runs l l V id

theorem low_look (job runs l V) : (look D g job).simulate (low D g owner κ₁ κ₂) (st D g runs l V) =
    .pure (shown (view D g job (runs job)), st D g runs l V) := by
  simp only [look]; split
  next e =>
    refine (low_deliver D g owner κ₁ κ₂ job _ _ runs l V).trans ?_
    have : ((net D g job (runs job)).trace D.someone).sent D.someone = [] := by simp [Net.trace, net, e]
    simp only [this, List.getElem?_nil, Option.elim_none, update_self]
  next e =>
    rw [static_low]
    refine (stat_box D g { job, action := .send D.someone D.someone [] } runs l l V id).trans ?_
    simp only [step, ite_eq_right e, pure_eq, pure_bind', update_self, id]

structure Own {G : Group} (g : List G.Party) (R W : Run G) : Prop where
  joins : ∀ i, i ∈ g → W.joins i = R.joins i
  arrived : ∀ i j, i ∈ g ∨ j ∈ g → W.arrived i j = R.arrived i j

def blind (i : D.G.Party) (r : Output) : Output := if i ∈ g then r else ⟨r.opened, fun _ => []⟩

variable {D g} {c : List D.G.Party} {R W : Run D.G}

theorem Own.push (h : Own g R W) (i j x) : Own g (R.push i j x) (W.push i j x) :=
  ⟨h.joins, fun a b e => by have := h.arrived a b e; simp only [Run.push]; grind⟩

theorem Own.trace (h : Own g R W) {i} (e : i ∈ g) (c job) : (net D c job W).trace i = (net D c job R).trace i := by
  simp only [Net.trace, net, h.joins i e, fun j => h.arrived j i (.inr e)]

theorem trace_other (hc : c ⊆ g) {i} (e : i ∉ g) (job R) : (net D g job R).trace i = (net D c job R).trace i := by
  simp only [Net.trace, net, ite_eq_right e, ite_eq_right fun k => e (hc k)]

theorem splice_eq (hc : c ⊆ g) (h : Own g R W) (job) :
    shown (view D c job R) = shown (splice D g c (view D c job W) (shown (view D g job R))) ∧
    ∀ i, outputs (splice D g c (view D c job W) (shown (view D g job R))) i = (outputs (view D c job R) i).map (blind D g i) := by
  simp only [shown, splice, outputs, view, Net.view, View.mk.injEq]
  refine ⟨⟨funext fun i => funext fun j => ?_, funext fun i => ?_⟩, fun i => ?_⟩ <;> by_cases e : i ∈ g
  · rw [ite_eq_left e, h.trace e c job]
  · rw [ite_eq_right e, trace_other hc e job R]
    by_cases k : j ∈ c
    · simp [k, hc k]
    · by_cases d : j ∈ g <;> simp [d, k, Function.comp_def]
  · rw [ite_eq_left e, h.trace e]
  · rw [ite_eq_right e, trace_other hc e]; cases ((net D c job R).trace i).status <;> rfl
  · rw [ite_eq_left e, h.trace e]; cases ((net D c job R).trace i).status <;> simp [blind, e]
  · rw [ite_eq_right e, trace_other hc e]; cases ((net D c job R).trace i).status <;> simp [blind, e]

variable (D g c) in
/-- The move (a, pk) of the adaptive game is matched by the move (a', pk') of the copy. -/
def Relays (runs : Job D.G → Run D.G) (W : Run D.G) (l l' : List (Batch D.G × Bits)) (V : List D.G.Vote × D.C.Signed) (job : Job D.G)
    (a : Action D.G.n) (pk : PK D.C.P) (a' : Action D.G.n) (pk' : PK D.C.P) : Prop :=
  Twins (fun R y => Own g R y.1 ∧ y.2 = st D g (update runs job R) l' V) (step D c ⟨job, a, pk⟩ (runs job))
    ((relay D g c ⟨job, a', pk'⟩ W).simulate (low D g owner κ₁ κ₂) (st D g runs l V))

variable {runs : Job D.G → Run D.G} {job : Job D.G} {l l' : List (Batch D.G × Bits)} {V : List D.G.Vote × D.C.Signed}

theorem relays_send (hc : c ⊆ g) (h : Own g (runs job) W) (i j x pk) :
    Relays D g owner κ₁ κ₂ c runs W l l V job (.send i j x) pk (.send i j x) pk := by
  simp only [Relays, relay, step]
  split
  next e =>
    rw [low_send D g owner κ₁ κ₂ (hc e)]
    exact Twins.pure ⟨h.push i j x, rfl⟩
  next => exact Twins.pure ⟨h, congrArg (st D g · l V) (update_self runs job).symm⟩

theorem relays_deliver (hc : c ⊆ g) (h : Own g (runs job) W) (i j pk) :
    Relays D g owner κ₁ κ₂ c runs W l l V job (.deliver i j) pk (.deliver i j) pk := by
  simp only [Relays, relay, step]
  split
  next e =>
    rw [h.trace e c job, h.arrived i j (.inl e)]
    cases (((net D c job (runs job)).trace i).sent j)[((runs job).arrived i j).length]? with
    | none => exact Twins.pure ⟨h, congrArg (st D g · l V) (update_self runs job).symm⟩
    | some x =>
      simp only [Option.elim_some]
      rw [low_send D g owner κ₁ κ₂ e]
      exact Twins.pure ⟨h.push i j x, rfl⟩
  next e =>
    rw [simulate_bind, low_look, pure_bind', simulate_bind, low_deliver, ← trace_other hc e job _]
    refine Twins.pure ⟨?_, rfl⟩
    show Own g _ (Option.elim (if decide (j ∈ g) = true then _ else _ : List Msg)[(W.arrived i j).length]? W (W.push i j))
    by_cases d : j ∈ g
    · rw [ite_eq_left (decide_eq_true d), h.arrived i j (.inr d)]
      cases (((net D g job (runs job)).trace i).sent j)[((runs job).arrived i j).length]?
      · exact h
      · exact h.push ..
    · have (x y : Option Msg) : Own g (x.elim (runs job) ((runs job).push i j)) (y.elim W (W.push i j)) := by
        cases x <;> cases y <;> refine ⟨h.joins, fun a b k => ?_⟩ <;> have := h.arrived a b k <;> simp only [Option.elim, Run.push] <;> grind
      exact this _ _

theorem relays_own (h : Own g (runs job) W) {i} (e : i ∈ g) (d x pk) :
    Relays D g owner κ₁ κ₂ c runs W l l V job (.join i d x) pk (.join i d x) pk := by
  simp only [Relays, relay, ite_eq_left e, step_simulate]
  simp only [step, bind_eq, pure_eq, bind_assoc', pure_bind']
  refine twins_draw _ fun a => .pure ⟨⟨fun j k => by simp only [h.joins i e, h.joins j k], h.arrived⟩, ?_⟩
  have this (y k) : net D g k (update runs job { runs job with joins := fun j => if j = i then y else (runs job).joins j } k) = net D g k (runs k) := by
    unfold update; split
    next q => subst q; exact congrArg (Net.mk · _) (funext fun j => by by_cases q : j = i <;> simp [q, e])
    next => rfl
  simp only [st, view, this]

theorem relays_other (h : Own g (runs job) W) {i} (e : i ∉ g) (d x' pk') {x}
    (ho : offer D κ₂ g owner (st D g runs l V).1 i job = some x) (hl : allowed D l i job = some l') :
    Relays D g owner κ₁ κ₂ c runs W l l' V job (.join i d x.2) x.1 (.join i d x') pk' := by
  have := stat_box D g ⟨job, .join i d x.2, x.1⟩ runs l l' V some
  have k : stat D g owner κ₂ (.join job i d) (st D g runs l V) = _ := Eq.trans (by
    simp only [stat, closed, ho, show (st D g runs l V).1.started = l from rfl, hl, Option.elim_some]) this
  simp only [Relays, relay, ite_eq_right e]
  rw [simulate_bind, static_low, k]
  simp only [step, bind_eq, pure_eq, bind_assoc', pure_bind', simulate_pure]
  exact twins_draw _ fun a => .pure ⟨⟨fun j k => (h.joins j k).trans (ite_eq_right fun q : j = i => e (q ▸ k)).symm, h.arrived⟩, rfl⟩

end Faest.Shamir.E2E.Adaptive
