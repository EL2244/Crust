-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameSettle`.
import MoulinHelped.Adaptive.Counted.Proof.Code.GameRun
import MoulinHelped.Adaptive.Counted.Proof.Code.GameServe
import MoulinHelped.Adaptive.Counted.Proof.Code.GameSteps
import MoulinHelped.Adaptive.Counted.Proof.Code.SafeBase
import MoulinHelped.Adaptive.Static.Proof.TopCallsState
open Cost
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Adaptive.Code.Game MoulinHelped.Adaptive.Code.Safe MoulinHelped.Safe
variable {G : Setup} {k : Kit G} {α γ Q : Type} {R : Q → Type} {β π : ℕ} {E : Library} {v w : Val} {c c' : Code} {m n : ℕ} {δ : ℝ≥0∞} {J : Port Q R}

theorem exKeep {x : α} {r : Cost.Rep α} {p : Prog Q R γ} {r' : Cost.Rep γ} (h : Ev E v x r c m) (h' : ∀ u, r x u → Cost.Ex E δ J (pair v u) p r' c' n) :
    Cost.Ex E δ J v p r' (.comp c' (.pair .id c)) (m + n + 3) :=
  exLe (Ex.from ((ev_id (r := same v) (x := ()) rfl).two h) fun _ ⟨_, u, e, g, g'⟩ => e ▸ g ▸ h' u g') (by omega)
theorem exSome {o : Option α} {r : Cost.Rep α} {p : Prog Q R γ} {q : α → Prog Q R γ} {r' : Cost.Rep γ} {c'' : Code} {n' : ℕ} (h : Ev E v o (maybe r) c m)
    (h' : Cost.Ex E δ J v p r' c' n) (h'' : ∀ x u, o = some x → r x u → Cost.Ex E δ J (pair v u) (q x) r' c'' n') :
    Cost.Ex E δ J v (o.elim p q) r' (orElse c c'' c') (m + max n n' + 11) :=
  Ex.caseOption (r := fun x u => o = some x ∧ r x u) (·.elim p q) (h.as fun _ g => by cases o; exacts [g, ⟨g.1, rfl, g.2⟩]) h'
    fun z => h'' _ _ z.ok.1 z.ok.2
theorem ev_first {x : α × γ} {r r'} (h : Cost.both r r' x w) : Ev E (pair v w) x.1 r (.comp .fst .snd) 3 := ⟨_, _, rfl, h.1, le_rfl⟩
theorem ev_second {x : α × γ} {r r'} (h : Cost.both r r' x w) : Ev E (pair v w) x.2 r' (.comp .snd .snd) 3 := ⟨_, _, rfl, h.2, le_rfl⟩
theorem _root_.Cost.Ev.got {o : Option α} {x : α} {r : Cost.Rep α} (h : Ev E v o (maybe r) c m) (e : o = some x) : Ev E v x r (.comp .snd c) (m + 2) :=
  h.comp fun _ u => ⟨_, _, rfl, (e ▸ u : maybe r (some x) _).2, le_rfl⟩
theorem ev_late [Lends E G k β π] {l : List (OnlineRun G)} {i : ℕ} {x} {m' : ℕ} (h : Ev E v l (lates β) c m) (h' : Ev E v i cnt c' m') (e : l[i]? = some x) :
    Ev E v x (lateRun β) (.comp .snd (.comp (lateAt_made k).code (.pair c c'))) (m + m' + 46 * 2 ^ 33 + 2 ^ 13 + π) :=
  ((use2 h h' ((lateAt_made k).spec E β π _ l i)).got e).le (by omega)
abbrev lateFront (β : ℕ) (a : OnlineRun G) : Cost.Rep (PostCommit G (Option ReadyBatch)) := fun p =>
  front β a.transcript.task a.own.2 (asked β a.own.2) answer (maybe pool) (p, [])
theorem lateFront_made (k : Kit G) : Made (2 ^ 24 + 2 ^ 8) fun c => ∀ E β π [Lends E G k β π] (a : OnlineRun G) p n wa wp, lateRun β a wa →
    going β (lateKind β G) a.transcript a.party n p wp → Ev E (pair wa wp) p (lateFront β a) c (1416 * 2 ^ 38 + 2 ^ 8 + 2976 * π) :=
  ⟨.comp (flowAt_made k).code (.pair (.pair (.comp (placeCode 0) (.comp (placeCode 1) .fst)) (three (.comp (placeCode 0) .fst)
      (.comp .snd (.comp (placeCode 2) .fst)) (.comp .fst .snd))) (.comp .snd .snd)),
    fun E β π _ a p n wa wp h ⟨_, l, _, _, ⟨s, e, e₀⟩, e₁, e₂, _⟩ => by
    have := ((flowAt_made k).spec E β π a.transcript.task a.party a.own.2 s _ _ _ h.2.2.1.1 h.1.1 h.2.2.2.1.2 e₀).out l _ e₁
    rw [← e, show play Answer.get l _ = _ from e₂, ← h.2.1.1] at this
    exact (Ev.comp (e := ()) (r := same (pair (tuple [place 0 (place 1 wa), place 0 wa, (place 2 wa).snd, wp.fst]) wp.snd))
      ⟨_, _, rfl, rfl, le_rfl⟩ fun _ g => (g ▸ this).as (e' := p) (r' := lateFront β a) fun _ => id).le (by simp only [sizes]; omega), Sized.out.trans (by decide +kernel)⟩
abbrev onPart (c : Code) : Code := .comp c (.pair .fst (.comp .snd .snd))
theorem exFront {O Q' A γ' : Type} {R' : Q' → Type} {t : Task G} {o : O} {rQ : Cost.Rep Q'} {rA : Cost.Rep A} {r : Cost.Rep γ'} {p : PartySteps G O Q' R' γ'}
    {y : Prog Q R γ} {r' : Cost.Rep γ} {c₀ c₁ c₂ c₃ : Code} {n₀ n₁ n₂ n₃ : ℕ} (h : Ev E v p (fun p => front β t o rQ rA r (p, [])) c m)
    (h₀ : ∀ b u, p = .done b → r b u → Cost.Ex E δ J (pair v u) y r' c₀ n₀) (h₁ : ∀ u, p = .fail → Cost.Ex E δ J (pair v u) y r' c₁ n₁)
    (h₂ : ∀ s g u, p = .send s g → flown t (s, s.body o) u → Cost.Ex E δ J (pair v u) y r' c₂ n₂)
    (h₃ : ∀ x g u, p = .ask x g → rQ x u → Cost.Ex E δ J (pair v u) y r' c₃ n₃) :
    Cost.Ex E δ J v y r' (.comp (Cost.pick (.comp .fst .snd) [onPart c₀, onPart c₁, onPart c₂, onPart c₃] 0) (.pair .id (.comp .fst c)))
           (m + max (max n₀ n₁) (max n₂ n₃) + 80) := by
  refine exLe (exKeep (n := max (max n₀ n₁) (max n₂ n₃) + 70) (r := fun p u => ∀ w, events β rA [] w → front β t o rQ rA r (p, []) (pair u w))
    (h.comp (m' := 1) fun _ u => ⟨_, _, rfl, fun w e => ⟨e, u.2⟩, le_rfl⟩) fun u e => ?_) (by omega)
  have e := (e _ (many_nil.2 rfl)).2
  have g : run E (.comp .fst .snd) (pair v u) = pure (u.fst, 3) := rfl
  have g' : run E (.pair .fst (.comp .snd .snd)) (pair v u) = pure (pair v u.snd, 5) := rfl
  cases p
  · exact exLe (Ex.pick (e.1 ▸ g) rfl ((h₀ _ _ rfl e.2).after g')) (by simp only [sizes]; omega)
  · exact exLe (Ex.pick (e ▸ g) rfl ((h₁ _ rfl).after g')) (by simp only [sizes]; omega)
  · exact exLe (Ex.pick (e.1 ▸ g) rfl ((h₂ _ _ _ rfl e.2).after g')) (by simp only [sizes]; omega)
  · exact exLe (Ex.pick (e.1 ▸ g) rfl ((h₃ _ _ _ rfl e.2).after g')) (by simp only [sizes, sizes']; omega)

def Ready (s : State G) (c : ℕ) (d : Transcript G) (j : Party G) (a : OnlineRun G) : Prop :=
  s.runs[c]? = some a ∧ a.party = j ∧ a.transcript = d ∧ a.wait = none ∧ a.result.join = none ∧ s.fast.waits.lookup c = none
theorem Ready.kin {s s' : State G} {c d j a} (h : Ready s c d j a) (e : Kin s s') : ∃ a', Ready s' c d j a' := by
  have := congrArg (·[c]?) e.1
  simp only [List.getElem?_map, h.1, Option.map_some, Option.map_eq_some_iff, Prod.mk.injEq] at this
  obtain ⟨a', e₀, e₁, e₂, e₃, e₄, -⟩ := this
  exact ⟨a', e₀, e₁.trans h.2.1, e₂.trans h.2.2.1, e₃.trans h.2.2.2.1, e₄ ▸ h.2.2.2.2.1, e.2 ▸ h.2.2.2.2.2⟩
def flyOn (c : ℕ) (f : Outgoing G OutputShares) (g : Broadcast G → (Party G → MoulinMajority.Vals) → PostCommit G (Option ReadyBatch)) (s : State G) (a : OnlineRun G) : Response G × State G :=
  let b := f.body a.own.2; let y := a.send f b g s.tags; (.sent b, { s with runs := s.runs.set c y.1, tags := y.2 })
theorem flyOn_made (k : Kit G) : Made (2 ^ 25) fun c => ∀ E β π [Lends E G k β π] [Bad] n i (s : State G) (x : ℕ) f g d j a wx wp ws,
    cnt x wx → going β (lateKind β G) d j i (.send f g) wp → state β n s ws → Ready s x d j a →
    Ev E (pair wx (pair wp ws)) (flyOn x f g s a) (Cost.both said (state β n)) c (1589 * 2 ^ 38 + 3338 * π) :=
  ⟨_, fun E β π _ _ n i s x f g d j a wx wp ws h₀ h₁ h₂ ⟨e, e₁, e₂, e₃, e₄, e₇⟩ => by
    subst e₁ e₂
    have : Has _ x wx := ⟨h₀⟩; have : Has _ (PartySteps.send f g) wp := ⟨h₁⟩; have : Has _ s ws := ⟨h₂⟩
    refine' ((ev_late (ev s.runs) (ev x) e).keep fun wa ha => ?a).le ?b
    case a =>
      have : Has _ a wa := ⟨ha⟩
      refine' ((use2 (ev a) (ev (PartySteps.send f g)) ((lateFront_made k).spec E β π a _ i)).comp
        (e' := (f, f.body a.own.2)) (r' := flown a.transcript.task) (c' := .comp .snd .fst) fun _ u => ⟨_, _, rfl, u.2.2, le_rfl⟩).keep fun wy hy => ?c
      case c =>
        generalize hz : (f, f.body a.own.2) = y at hy
        obtain rfl : f = y.1 := by rw [← hz]
        have e₅ : y.1.body a.own.2 = y.2 := by rw [← hz]
        have : Has _ y wy := ⟨hy⟩
        refine' (use2 ((ev a).two (ev y)) ((ev (PartySteps.send y.1 g)).two (ev s.tags)) (e := a.send y.1 y.2 g s.tags)
          (s := Cost.both (lateRun β) (tagged β)) ?d).keep fun wz hz => ?e
        case d =>
          rintro _ _ ⟨_, _, rfl, p₀, p₁⟩ ⟨_, _, rfl, p₂, p₃⟩
          exact (send_made k).spec E β π _ _ _ _ _ _ _ _ _ a y g _ i _ _ _ _ p₀ e₄ p₁ p₂ p₃
        case e =>
          simp only [flyOn, e₅]
          have e₆ : placeOf (a.send y.1 y.2 g s.tags).1 = placeOf a := rfl
          generalize a.send y.1 y.2 g s.tags = z at hz e₆
          have : Has _ z wz := ⟨hz⟩
          exact ev_pair (Game.ev_sent (ev y.2)) (ev_state (s := { s with runs := s.runs.set x z.1, tags := z.2 }) (by simpa using h₂.1.1) h₂.1.2
            (use3 (ev s.runs) (ev x) (ev z.1) fun _ _ _ p₀ p₁ p₂ => (lateSet_made k).spec E β π _ _ _ _ _ _ p₀ p₁ p₂ ⟨a, e, e₆⟩)
            (ev z.2) (ev s.stored) (ev s.reports) (ev s.sessions) (state_flags (ev s)) ((ev s.fast).as fun _ q => q.set e₇))
    case b => omega, Sized.out.trans (by decide +kernel)⟩
theorem setLate_made (k : Kit G) : Made (2 ^ 17) fun c => ∀ E β π [Lends E G k β π] [Bad] n (s : State G) (x : ℕ) a ws wx wa,
    state β n s ws → cnt x wx → lateRun β a wa → (∃ a₀ ∈ s.runs[x]?, placeOf a = placeOf a₀) → s.fast.waits.lookup x = none →
    Ev E (tuple [ws, wx, wa]) { s with runs := s.runs.set x a } (state β n) c (47 * 2 ^ 33 + 2 ^ 14 + π) :=
  ⟨_, fun E β π _ _ n s x a ws wx wa h₀ h₁ h₂ e e' => by
    have : Has _ s ws := ⟨h₀⟩; have : Has _ x wx := ⟨h₁⟩; have : Has _ a wa := ⟨h₂⟩
    rw [tuple3]
    exact (ev_state (s := { s with runs := s.runs.set x a }) (by simpa using h₀.1.1) h₀.1.2
      (use3 (ev s.runs) (ev x) (ev a) fun _ _ _ p₀ p₁ p₂ => (lateSet_made k).spec E β π _ _ _ _ _ _ p₀ p₁ p₂ e)
      (ev s.tags) (ev s.stored) (ev s.reports) (ev s.sessions) (state_flags (ev s)) ((ev s.fast).as fun _ q => q.set e')).le (by omega), Sized.out.trans (by decide +kernel)⟩
theorem modify_set {l : List α} {i : ℕ} {x : α} (f : α → α) (e : l[i]? = some x) : l.modify i f = l.set i (f x) :=
  List.ext_getElem? fun j => by
    have := (List.getElem?_eq_some_iff.1 e).1
    rw [List.getElem?_modify, List.getElem?_set]; split_ifs with g <;> simp_all
theorem readied_made (k : Kit G) : Made (2 ^ 18) fun c => ∀ E β π [Lends E G k β π] (a : OnlineRun G) b wa wb, lateRun β a wa → maybe pool b wb →
    a.wait = none → (b.isSome → a.transcript.past.length ≤ 35) →
    Ev E (pair wa wb) (a.deposit b, a.ready b) (Cost.both said (lateRun β)) c (7 * 2 ^ 38 + 2 ^ 30 + 656 * π) :=
  ⟨_, fun E β π _ a b wa wb h₀ h₁ e e' => by
    have : Has _ a wa := ⟨h₀⟩; have : Has _ b wb := ⟨h₁⟩
    have g₀ : ∀ v c m, Ev E v a (lateRun β) c m → Ev E v a.own.2 keep _ _ := fun v c m h =>
      (h.place (y := a.own) (r' := Cost.both cnt keep) 2 fun _ u => u.2.2.2.1).comp (c' := .snd) (m' := 1) fun _ u => ⟨_, _, rfl, u.2, le_rfl⟩
    have g₁ : Ev E (pair wa wb) (a.ready b).own.2 keep _ _ :=
      Ev.caseOption (·.elim a.own.2 fun p => update a.own.2 .part (depositShare a.transcript.task a.party p a.own.2)) (ev_snd h₁) (g₀ _ _ _ (ev a)) fun z =>
        have g := g₀ (pair (pair wa wb) z.w) _ _ (ev a)
        have g' := use2 (ev a.transcript.task) (ev_three (ev a.party) (ev_snd z.ok) g) (s := vals) (e := depositShare a.transcript.task a.party z.a a.own.2) (by
          rintro _ _ p ⟨_, _, _, rfl, ⟨rfl, -⟩, p₁, p₂⟩; exact (termAt_made k).spec E β π _ a.party z.a _ _ _ _ p h₀.1.1 p₁ p₂)
        ev (update a.own.2 .part (depositShare a.transcript.task a.party z.a a.own.2))
    refine' (g₁.keep fun wo ho => ?a).le ?b
    case a =>
      have g₂ := ev_snd (E := E) (v := pair wa wb) ho
      have g₃ : Ev E (pair (pair wa wb) wo) a.own (Cost.both cnt keep) _ _ := ev a.own
      exact ev_pair (evIte (Ev.want (e := b.isSome = true ∧ ¬ a.party ∈ a.transcript.task.signers) (r := sized 2))
        (fun _ => Game.ev_sent (ev_summed (ev ((a.ready b).own.2 .part)) ev_vals0)) fun _ => ev_quiet)
        (ev_running (x := a.ready b) h₀.1.1 (by simp [OnlineRun.ready, e]) (ev a.party) (ev a.transcript) (ev_pair (ev a.own.1) g₂) (ev a.log.head?) (ev (waiting a))
          ((Ev.caseOption (· >>= fun y => pure (some y)) (ev b) evNone fun z => (ev_snd z.ok).some.some).as fun _ q =>
            ⟨q, fun g => e' (by cases b <;> simp_all [OnlineRun.ready])⟩))
    case b => exact Lin.le π (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
variable (k) (C : Codes)
def Settles (i : ℕ) (c : Code) : Prop := ∀ E β π [Lends E G k β π] δ (Q : Type) (R : Q → Type) (J : Port Q R) [Bad] (Y : Aids G Q R) N,
  Hooked β E δ J Y C N → ∀ n (s : State G) (x : ℕ) p d j a wx wp ws, n + i < 2 ^ 299 →
  cnt x wx → going β (lateKind β G) d j i p wp → state β n s ws → Ready s x d j a →
  Cost.Ex E δ J (pair wx (pair wp ws)) (State.settle Y.η x p s) (Cost.both said (state β (n + i))) c
         (3007 * 2 ^ 38 + 6315 * π + N.B + i * (1930 * 2 ^ 38 + 3105 * π + 2 ^ 10 * N.f))
theorem settle_step (next : Code) : Made (2 ^ 26 - 2 ^ 23 - 1 + C.H.size + C.B.size + next.size) fun c =>
    ∀ i, (∀ j, i = j + 1 → Settles k C j next) → Settles k C i c :=
  ⟨_, fun i ih E β π _ δ Q R J _ Y N hk n s x p d j a wx wp ws hn h₀ h₁ h₂ h₃ => by
    obtain ⟨e, rfl, rfl, e₃, e₄, e₅⟩ := id h₃
    have : Has _ x wx := ⟨h₀⟩; have : Has _ p wp := ⟨h₁⟩; have : Has _ s ws := ⟨h₂⟩
    refine' exLe (exKeep (ev_late (ev s.runs) (ev x) e) fun wa ha => ?a) ?b
    case a =>
      have : Has _ a wa := ⟨ha⟩
      refine' exFront (use2 (ev a) (ev p) ((lateFront_made k).spec E β π a _ i)) (fun b wb g hb => ?c) (fun _ g => ?d)
        (fun y g wy q hy => ?e) (n₃ := 1589 * 2 ^ 38 + 2 ^ 36 + 3338 * π + N.B + i * (1930 * 2 ^ 38 + 3105 * π + 2 ^ 10 * N.f)) fun y g wy q hy => ?f
      case c =>
        subst g
        obtain ⟨_, _, _, _, -, -, -, -, -, q₀, -, q₁, -⟩ := id h₁
        rw [State.settle, modify_set _ e, e, Option.elim_some]
        exact exPure ((use2 (ev a) (ev_snd hb) fun _ _ p₀ p₁ => (readied_made k).spec E β π a b _ _ p₀ p₁ e₃ fun g => by
          have := q₁ g; omega).keep fun wz hz => ev_pair (ev_first hz) ((use3 (s := state β n) (ev s) (ev x) (ev_second hz)
          fun _ _ _ p₀ p₁ p₂ => (setLate_made k).spec E β π n s x _ _ _ _ p₀ p₁ p₂ ⟨a, e, rfl⟩ e₅).as (r' := state β (n + i))
            fun _ q => state.mono (n := n) q (by omega)))
      case d => subst g; exact exPure (ev_pair ev_quiet ((ev s).as fun _ q => state.mono q (by omega)))
      case e =>
        subst q
        have gs : Ev E (pair (pair (pair wx (pair wp ws)) wa) wy) y.step step _ _ :=
          (ev_snd hy).place 4 fun _ ⟨_, _, _, _, e, u⟩ => e ▸ u.2.2.2.1
        rw [State.settle, e, Option.elim_some]
        refine' exBind (exUse3 (ev a) gs (ev s) (hk.before n (by omega) a y.step s)) fun z => ?g
        case g =>
          obtain ⟨a', q⟩ := h₃.kin z.ok.2
          rw [q.1, Option.getD_some]
          exact exPure (a := flyOn x y g z.a a') ((use2 (ev x) ((ev (PartySteps.send y g)).two (ev_snd z.ok.1)) fun _ _ p₀ ⟨_, _, e, p₁, p₂⟩ =>
            e ▸ (flyOn_made k).spec E β π n i z.a x y g _ _ a' _ _ _ p₀ p₁ p₂ q).as fun _ q => ⟨q.1, q.2.mono (by omega)⟩)
      case f =>
        subst q
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := let ⟨_, _, _, _, _, _, _, _, _, _, _, _, q⟩ := h₁; ⟨i - 1, by have := q.1; omega⟩
        have ok : (lateKind β G).ok y := let ⟨_, _, _, _, _, _, _, _, _, _, _, q, _⟩ := h₁; q.1
        rw [State.settle, e, Option.elim_some]
        refine' exLe (exBind (hk.lift _ _ _ _ _ (exUse3 (ev s) (ev a) (ev_snd hy) fun _ _ _ p₀ p₁ p₂ =>
          (serve_made k).spec E β π δ N.f n s a y _ _ _ (by omega) p₀ p₁ p₂ ok)) fun z => ?h) ?i
        case h =>
          obtain ⟨⟨y', s'⟩, wz, hz⟩ := z
          obtain ⟨⟨o, q, q₀⟩, q₁, q₂⟩ := id hz
          obtain rfl : Answer.get y o = y' := q
          have g₀ : Ev E (pair (pair (pair (pair wx (pair wp ws)) wa) wy) wz) o answer (.comp .fst .snd) 3 := ⟨_, _, rfl, q₀, le_rfl⟩
          have g₁ : Ev E (pair (pair (pair (pair wx (pair wp ws)) wa) wy) wz) s' (state β (n + 1)) (.comp .snd .snd) 3 := ⟨_, _, rfl, q₁, le_rfl⟩
          exact (exUse2 (ev x) ((going.answer (K := lateKind β G) (ev (PartySteps.ask y g)) g₀).two g₁) fun _ _ p₀ ⟨_, _, e', p₁, p₂⟩ =>
            e' ▸ ih j rfl E β π δ Q R J Y N hk (n + 1) s' x _ _ _ a _ _ _ (by omega) p₀ p₁ p₂
              ⟨q₂.1 ▸ e, rfl, rfl, e₃, e₄, q₂.2 ▸ e₅⟩).mono (fun _ _ q => ⟨q.1, q.2.mono (by omega)⟩) le_rfl
        case i => rw [Nat.add_mul j 1, one_mul]; omega
    case b => omega, by
      have : Sized C.H C.H.size := ⟨le_rfl⟩; have : Sized C.B C.B.size := ⟨le_rfl⟩; have : Sized next next.size := ⟨le_rfl⟩
      exact Sized.out.trans (by simp only [zero_add, Nat.reduceAdd, sizes, sizes']; omega)⟩
theorem settle_made : Made (3 * 2 ^ 26 - 2 ^ 24 + 3 * C.H.size + 3 * C.B.size) fun c => ∀ i ≤ 2, Settles k C i c :=
  have h₀ := settle_step k C (.num 0); have h₁ := settle_step k C h₀.code; have h₂ := settle_step k C h₁.code
  ⟨h₂.code, fun i e => h₂.spec i fun j e₁ => h₁.spec j fun l e₂ => h₀.spec l fun _ e₃ => by omega, by
    have := h₀.choose_spec.2; have := h₁.choose_spec.2; have := h₂.choose_spec.2
    simp only [Made.code, Code.size, sizes] at *; omega⟩
end MoulinHelped.Adaptive.Code
