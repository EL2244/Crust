import Refine.MoulinMajorityFull.Proof.CoordinatorCodeRunStateSpread
import Refine.MoulinMajorityFull.Proof.CoordinatorLateAsk
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.OnlineRunLaws
open Common Refine.MoulinMajorityFull.Coordinator.Committed MoulinMajority
open moulin_majority_full.coordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t tt : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {d : coordinator.Relay} {D : RunState G}
open Refine.MoulinMajorityFull.Coordinator.AtRunState' Refine.MoulinMajorityFull.Online

structure OnlineAt (tt : MoulinMajority.Task G) (D₀ : RunState G) (ts : List ℕ) (k : ℕ) (u : OnlineU) (d : coordinator.Relay) (D : RunState G) : Prop where
  (is : RunStateIn tt d D) (t : D.l.task = D₀.l.task) (late : 17 ≤ D.l.start) (n : D.l.n = D.l.start + k) (attempts : D.l.attempts = ts.length) (due : D.due = none)
  (small : D.l.live ≤ 32 ∧ D.l.taken ≤ 32) (key : D.key = D₀.key) (zs : D.zs = D₀.zs)
  (picks : (u.1 = fun _ => none) ∨ D.picks = u.1 ∧ D.wt = u.2.1) (live : 4 ≤ k → D.l.live = (ts.filter fun τ => (u.1 τ).map (·.c) ≠ none).length)
  (opened : k = 5 → D.opened = u.2.2 ∧ D.l.taken = (List.range D.l.live).countP fun n => (u.2.2 n).1 = 1)
  (plain : D.l.task.slots = 0)
namespace AtRunState'
variable {X : Tables} {α β : Type}
theorem asked_left {p : Prg α} (f : α → Prg β) {l z} (h : z ∈ pointsAsked X p.run l) : z ∈ pointsAsked X (p >>= f).run l := by
  rw [pointsAsked_prg_bind]; exact List.mem_append_left _ h
theorem asked_right {p : Prg α} {a} (c : Computes X p a) {f : α → Prg β} {l z} (h : z ∈ pointsAsked X (f a).run l) :
    z ∈ pointsAsked X (p >>= f).run l := by
  rw [pointsAsked_prg_bind, c]; exact List.mem_append_right _ h
theorem asked_each : ∀ (n : ℕ) {f : Fin n → Prg α} {v : Fin n → α}, (∀ i, Computes X (f i) (v i)) → ∀ i {l z},
    z ∈ pointsAsked X (f i).run l → z ∈ pointsAsked X (each n f).run l
  | n + 1, _, _, h, i, _, _, m => by
    rw [each]
    cases i using Fin.cases with
    | zero => exact asked_left _ m
    | succ i => exact asked_right (h 0) (asked_left _ (asked_each n (fun i => h i.succ) i m))
theorem of_spec {c : Result α} {a} {P : α → Prop} (e : c = ok a) (h : c ⦃ x => P x ⦄) : P a := by rw [e] at h; exact (spec_ok _).1 h
theorem live_count {ts : List ℕ} (p : ℕ → Bool) (off : ∀ τ, τ ∉ ts → p τ = false) (nd : ts.Nodup) (lt : ∀ τ ∈ ts, τ < 32) :
    (List.range 32).countP p = (ts.filter p).length := by
  rw [List.countP_eq_length_filter]
  refine ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) (nd.filter _)).2 fun τ => ?_).length_eq
  simp only [List.mem_filter, List.mem_range]
  exact ⟨fun ⟨_, a⟩ => ⟨by by_contra u; simp [off τ u] at a, a⟩, fun ⟨a, b⟩ => ⟨lt τ a, b⟩⟩
theorem OnlineAt.stage {D₀ ts k u step f} (h : OnlineAt tt D₀ ts k u d D) (some' : ts ≠ []) (few : ts.length ≤ 32) (hk : k < 5)
    (lv : (D.lively step).l.live ≤ 32) (F : (onlineRounds D.l.task ts.length (D.lively step).l.live D.l.taken).getD k [] = [f]) : Stage D step f := by
  have z : D.l.attempts ≠ 0 := by rw [h.attempts]; exact mt List.length_eq_zero_iff.1 some'
  have := h.n; have := h.late
  refine ⟨?_, by omega, by omega, by omega, by omega, ⟨h.attempts ▸ few, lv, h.small.2⟩, h.plain⟩
  show (if D.l.attempts = 0 then _ else (onlineRounds D.l.task D.l.attempts _ D.l.taken).getD (D.l.n - D.l.start) []) = _
  rw [if_neg z, h.attempts, show D.l.n - D.l.start = k by omega]; exact F
structure Follows (D E : RunState G) (live : ℕ) : Prop where
  (t : E.l.task = D.l.task) (start : E.l.start = D.l.start) (n : E.l.n = D.l.n + 1) (attempts : E.l.attempts = D.l.attempts) (live' : E.l.live = live)
  (taken : E.l.taken ≤ live) (key : E.key = D.key) (zs : E.zs = D.zs) (picks : E.picks = D.picks) (wt : E.wt = D.wt)
  (party : E.l.party = D.l.party) (sid : D.l.n ≠ 0 → E.l.sid = D.l.sid)
theorem follows (X : Tables) (D : RunState G) (step s c f) : Follows D (passed X (D.lively step) s c f) (D.lively step).l.live :=
  ⟨rfl, rfl, rfl, rfl, rfl, taken_le .., rfl, rfl, rfl, rfl, rfl, fun n => if_neg n⟩
theorem OnlineAt.two {D₀ ts d' P E lv} (h : OnlineAt tt D₀ ts 1 u0 d D) (a : Follows D P lv) (b : Follows P E P.l.live) (le : lv ≤ 32) (e : RunStateIn tt d' E)
    (due : E.due = none) : OnlineAt tt D₀ ts 3 u0 d' E := by
  have := h.n; have := a.n; have := b.n; have := a.start; have := b.start; have := h.late; have := a.live'; have := b.live'; have := b.taken
  exact ⟨e, b.t.trans (a.t.trans h.t), by omega, by omega, b.attempts.trans (a.attempts.trans h.attempts), due, ⟨by omega, by omega⟩,
    b.key.trans (a.key.trans h.key), b.zs.trans (a.zs.trans h.zs), .inl rfl, nofun, nofun,
    by rw [b.t, a.t]; exact h.plain⟩
theorem OnlineAt.second {D₀ ts P lv} (h : OnlineAt tt D₀ ts 1 u0 d D) (some' : ts ≠ []) (few : ts.length ≤ 32) (a : Follows D P lv) (le : lv ≤ 32) :
    Stage P .other (.echo "w listed" D.l.task.partyList D.l.task.partyList [(true, D.l.task.groups (1536 * ts.length))] []) := by
  have z : P.l.attempts ≠ 0 := by rw [a.attempts, h.attempts]; exact mt List.length_eq_zero_iff.1 some'
  have := h.n; have := a.n; have := a.start; have := h.late; have := a.taken; have := a.attempts.trans h.attempts
  refine ⟨?_, by omega, by omega, by omega, by omega, ⟨by omega, a.live'.le.trans le, by omega⟩, a.t ▸ h.plain⟩
  show (if P.l.attempts = 0 then _ else (onlineRounds P.l.task P.l.attempts _ _).getD (P.l.n - P.l.start) []) = _
  rw [if_neg z, this, show P.l.n - P.l.start = 2 by omega, a.t]; rfl
end AtRunState'
variable [X : MoulinMajority.Rust.Ext]
theorem runState_online_laws (tt : MoulinMajority.Task G) (D₀ : RunState G) {ts : List ℕ} (some' : ts ≠ []) (few : ts.length ≤ 32) (hi : i ∈ D₀.l.task.parties) (keep) :
    OnlineLaws Relay.Insts.Moulin_majority_fullOpenOpener (runStateLine tt) role (RunStateAt tt D₀.l.task) (OnlineAt tt D₀ ts) D₀.l.task i keep serve false ts where
  rel _ _ _ _ h := ⟨h.is, h.t, by have := h.n; have := h.late; omega, by have := h.n; omega⟩
  w1 d D fs dt h e _ := by
    rw [← h.t]
    obtain ⟨fi, ot⟩ : (∀ n kept, List.Forall₂ (FieldIs D.l.task n kept) fs.val [.echo "sign" D.l.task.partyList D.l.task.partyList]) ∧ _ :=
      ⟨fun n kept => by have := (of_spec e (empty_spec .Signing D.l.task n kept)).1; rwa [targetParties_zero h.plain] at this, (of_spec e (empty_spec .Signing D.l.task 0 false)).2⟩
    have := h.n; have := h.late
    show Meets _ _ _ (d.exchange_with fs dt) _ _ _
    rw [lateRound, runState_send, StateT.run_bind, show d.exchange_with fs dt = d.exchange_with fs dt >>= fun x => ok x from (bind_pure _).symm]
    refine send_one (step := .other) (spread := false) h.is (OnlineAt.stage (step := .other) h some' few (by omega) h.small.1 rfl) (.inl ⟨_, _, rfl⟩) fi ot (fun _ _ => rfl) fun y d' c b _ _ e' => ?_
    obtain ⟨z, ez⟩ : ∃ z, (landed X.toTables (D.lively .other) false c).1 = .done z := ⟨_, rfl⟩
    rw [ez]
    refine meets_computes (v := (.done z, passed X.toTables (D.lively .other) false c 0)) ?_ ⟨y, _, rfl, rfl,
      ⟨⟨e'.group, e'.sid, e'.digest, e'.logged, e'.kept, e'.staged, e'.clear⟩, e'.under, e'.late⟩, h.t, h.late, congrArg (· + 1) h.n, h.attempts, rfl,
      ⟨h.small.1, (taken_le ..).trans h.small.1⟩, h.key, h.zs, .inl rfl, nofun, nofun, h.plain⟩
    show Computes _ ((RunState.after false false >>= _).run _) _
    rw [StateT.run_bind, RunState.after]
    simp only [StateT.run_bind, StateT.run_get, pure_bind]
    rw [if_neg (fun u => absurd (show D.l.n + 1 ≤ 17 from u.2.trans_eq (if_pos h.plain)) (by omega)), if_neg (by simp [show (landed X.toTables (D.lively .other) false c).2.due = none from h.due])]
    exact computes_pure _
  spend D key A m := computes_up (computes_digest _ _) D
  spreadList d D n xv step count points h ec en _ _ pt := by
    rw [← h.t] at hi ⊢
    have lv : (D.lively step).l.live ≤ 32 := by cases step <;> first | exact h.small.1 | exact List.countP_le_length.trans (by simp)
    have l0 : ts.length ≠ 0 := mt List.length_eq_zero_iff.1 some'
    have := h.n; have := h.late
    refine meets_weaken (runState_spread_and_list_meets sided_q h.is (sp := .W) (li := .WListed) count en (OnlineAt.stage h some' few (by omega) lv (by rw [ec]; rfl))
      (fun c f => ec ▸ OnlineAt.second h some' few (follows _ D step true c f) lv) h.due (by omega) (by omega) hi _ rfl points pt keep serve xv)
      (fun _ _ a => a) ?_
    rintro r d' _ ⟨e', vals, y, c, f, c', g, rfl, rfl, a⟩
    exact ⟨OnlineAt.two h (follows _ D step true c f) (follows _ _ .other false c' g) lv e' rfl, vals, y, rfl, rfl, a⟩
  picks d D r A mu wt h := by
    have one (τ : Fin 32) : Computes X.toTables ((wt τ).elim (pure none) (pickOffset r (fun y => query (.ora (.h y))) A mu))
        ((wt τ).elim none fun P => Steer.steerOf r X.H A mu P) := by
      cases wt τ
      exacts [computes_pure _, computes_steer _ _ _ _]
    have all := (computes_each 32 one).map fun v τ => if h : τ < 32 then v ⟨τ, h⟩ else none
    rw [show (fun τ => if h : τ < 32 then (wt (⟨τ, h⟩ : Fin 32)).elim none (fun P => Steer.steerOf r X.H A mu P) else none) =
      fun τ => if τ < 32 then (wt τ).elim none (fun P => Steer.steerOf r X.H A mu P) else none from funext fun τ => by split_ifs <;> rfl] at all
    refine ⟨{ D with wt := wt, picks := _ }, ⟨⟨⟨h.is.group, h.is.sid, h.is.digest, h.is.logged, h.is.kept, h.is.staged, h.is.clear⟩, h.is.under, h.is.late⟩, h.t, h.late, h.n, h.attempts, h.due,
      h.small, h.key, h.zs, .inr ⟨rfl, rfl⟩, nofun, nofun, h.plain⟩, fun l => ⟨?_, fun τ P j lt e => ?_⟩⟩
    · refine (?_ : Computes _ _ _) l
      exact (computes_up all D).bind (computes_pure _)
    refine asked_left _ (asked_left _ ?_)
    rw [map_eq_pure_bind]
    refine asked_left _ (asked_each 32 one ⟨τ, lt⟩ ?_)
    simp only [e, Option.elim]
    refine asked_right (computes_each _ fun _ => (computes_ora _).map _) (asked_left _ (asked_each 16 (fun _ => (computes_ora _).map _) j ?_))
    exact List.mem_cons_self
  gv d D xv pick wt count points more h _ off nd lt ec _ pt := by
    rw [← h.t] at hi ⊢
    have lc : (D.lively (.testValue fun τ => (pick τ).map (·.c))).l.live = count.val :=
      (live_count _ (fun τ u => by simp [off τ u]) nd lt).trans ec.symm
    have cl : count.val ≤ 32 := ec ▸ (List.length_filter_le _ _).trans few
    refine meets_weaken (runState_named_meets sided_p h.is (nm := .Gv) more (absurd rfl) count (OnlineAt.stage h some' few (by omega) (lc ▸ cl) (by rw [lc]; rfl)) h.due (by omega)
      hi points pt keep serve xv) (fun _ _ a => a) ?_
    rintro r d' _ ⟨e', vals, y, c, rfl, rfl, a⟩
    exact ⟨⟨e', h.t, h.late, congrArg (· + 1) h.n, h.attempts, rfl, ⟨lc.le.trans cl, (taken_le ..).trans (lc.le.trans cl)⟩, h.key, h.zs, h.picks,
      fun _ => lc.trans ec, nofun, h.plain⟩, vals, y, rfl, rfl, a⟩
  acc d D xv gv pick wt count points h ec _ pt := by
    rw [← h.t] at hi ⊢
    have lc : D.l.live = count.val := (h.live le_rfl).trans ec.symm
    refine meets_weaken (runState_list_meets sided_p h.is (nm := .Acc) count (OnlineAt.stage (step := .accept gv) h some' few (by omega) h.small.1
      (by rw [← lc]; rfl)) h.due (by have := h.small.1; omega) hi points pt keep serve xv) (fun _ _ a => a) ?_
    rintro r d' _ ⟨e', vals, y, c, rfl, rfl, a⟩
    exact ⟨vals, y, rfl, rfl, ⟨e', h.t, h.late, congrArg (· + 1) h.n, h.attempts, rfl, ⟨h.small.1, (taken_le ..).trans h.small.1⟩, h.key, h.zs, h.picks,
      fun _ => h.live le_rfl, fun _ => ⟨rfl, rfl⟩, h.plain⟩, a⟩
end Refine.MoulinMajorityFull.Coordinator
