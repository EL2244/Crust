import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinHelped.Proof.KeyConsistency.AbovePassEnter
import MoulinHelped.Proof.Simulation.FrontParts
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles}

namespace Key
def newDig (s : State G) : OnlineMove G → Option (Transcript G)
  | .next c r _ => (s.runs[c]?).map fun a => ⟨a.transcript.task, r :: a.transcript.past⟩
  | .sign c ts msg => (s.runs[c]?).map fun a => ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩
  | _ => none

theorem leaves_weak {Q β : Type} {R : Q → Type} {P P' : β → Prop} {p : Prog Q R β} (h : Leaves P p)
    (i : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem serve_leaves (s : State G) (a : OnlineRun G) (x : Ask) :
    Leaves (fun r : x.Ans × State G => r.2.runs = s.runs ∧ r.2.tags = s.tags) (s.serve a x) := by
  cases x <;> first
    | exact leaves_map _ fun _ => ⟨rfl, rfl⟩
    | exact ⟨rfl, rfl⟩
theorem settle_leaves (c : ℕ) (p : PostCommit G (Option ReadyBatch)) : ∀ s : State G, Leaves (fun r : Response G × State G =>
    r.2.tags = s.tags ∨ ∃ a ∈ s.runs[c]?, ∃ e, r.2.tags = (a.party, a.transcript, e) :: s.tags) (State.settle realHooks c p s) := by
  induction p with
  | done b => intro s; exact .inl rfl
  | fail => intro s; exact .inl rfl
  | send f k => intro s; exact settle_fly_leaves c f k s _ fun y h => h.elim .inl fun ⟨a, ha, e, _⟩ => .inr ⟨a, ha, _, e⟩
  | ask x k ih =>
    intro s
    rcases h : s.runs[c]? with _ | a
    · simp only [State.settle, h, Option.elim]; exact .inl rfl
    · simp only [State.settle, h, Option.elim]
      refine leaves_bind (serve_leaves s a x) fun r ⟨hr, ht⟩ => ?_
      refine leaves_weak (ih r.1 r.2) fun q hq => ?_
      rw [hr, ht, h] at hq
      exact hq
theorem _root_.MoulinHelped.Fast.Key.leaves_true {Q β : Type} {R : Q → Type} (p : Prog Q R β) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
theorem _root_.MoulinHelped.Fast.Key.padded_tags (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    Leaves (fun r : Vals × State G => r.2.tags = s.tags) (State.padded a f x s) := by
  unfold State.padded
  split_ifs
  · exact leaves_bind (Fast.Key.leaves_true _) fun _ _ => rfl
  · exact rfl
theorem _root_.MoulinHelped.Fast.Key.brief_tags (c : ℕ) (x : Vals) (p : PostCommit G Unit) :
    ∀ s : State G, Leaves (fun r : Response G × State G => r.2.tags = s.tags) (State.fastSettle realHooks c x p s) := by
  induction p with
  | done b => intro s; exact rfl
  | fail => intro s; exact rfl
  | send f k =>
    intro s
    rcases h : s.runs[c]? with _ | a
    · simp only [State.fastSettle, h, Option.elim]; exact rfl
    · simp only [State.fastSettle, h, Option.elim, map_eq_pure_bind]
      exact leaves_bind (Fast.Key.padded_tags a f x s) fun r hr => hr
  | ask z k ih =>
    intro s
    rcases h : s.runs[c]? with _ | a
    · simp only [State.fastSettle, h, Option.elim]; exact rfl
    · simp only [State.fastSettle, h, Option.elim]
      refine leaves_bind (serve_leaves s a z) fun r ⟨_, ht⟩ => ?_
      exact leaves_weak (ih r.1 r.2) fun q hq => hq.trans ht
theorem answer_leaves (y : OnlineMove G) (s : State G) : Leaves (fun r : y.Reply × State G => r.2.tags = s.tags ∨
    ∃ (D : Transcript G) (e : Party G × (Party G → Vals)), newDig s y = some D ∧ r.2.tags = (e.1, D, e.2) :: s.tags)
    (State.answer realHooks y s) := by
  cases y with
  | ora z => exact leaves_map _ fun _ => .inl rfl
  | look => exact .inl rfl
  | peek c r =>
    simp only [State.answer]
    rcases h1 : s.runs[c]? with _ | a <;> rcases h2 : s.fast.waits.lookup c with _ | k <;> simp only
    all_goals first | exact .inl rfl | exact leaves_map _ fun _ => .inl rfl
  | next c r p =>
    simp only [State.answer]
    rcases h : s.runs[c]? with _ | a
    · exact .inl rfl
    · simp only
      rcases a.take s.tags (fun _ => False) r p with _ | (x | k)
      · exact .inl rfl
      · exact .inl rfl
      · refine leaves_weak (settle_leaves c k _) fun q hq => ?_
        rcases hq with e | ⟨a', ha', e, hq⟩
        · exact .inl e
        · rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, Option.mem_some_iff] at ha'
          subst ha'
          exact .inr ⟨_, (a.party, e), by simp [newDig, h], hq⟩
  | sign c ts msg =>
    simp only [State.answer]
    rcases h : s.runs[c]? with _ | a
    · exact .inl rfl
    · simp only
      have wv : ∀ (l : List (OnlineRun G)) (hl : l.length = s.runs.length) (met : ℕ) (k : PostCommit G (Option ReadyBatch)),
          Leaves (fun r : Response G × State G => r.2.tags = s.tags ∨ ∃ (D : Transcript G) (e : Party G × (Party G → Vals)),
            newDig s (.sign c ts msg) = some D ∧ r.2.tags = (e.1, D, e.2) :: s.tags)
          (State.settle realHooks s.runs.length k ⟨l ++ [⟨a.party, ⟨a.transcript.task, { request := (ts, msg) } :: a.transcript.past⟩, a.own, [], none, none⟩],
            s.tags, s.stored, s.reports, s.sessions, met, s.fast⟩) := by
        intro l hl met k
        refine leaves_weak (settle_leaves _ _ _) fun q hq => ?_
        rcases hq with e | ⟨a', ha', e, hq⟩
        · exact .inl e
        · simp only at ha'
          rw [List.getElem?_append_right (by omega), hl, Nat.sub_self] at ha'
          simp only [List.getElem?_cons_zero, Option.mem_some_iff] at ha'
          subst ha'
          exact .inr ⟨_, (a.party, e), by simp [newDig, h], hq⟩
      rcases hk : a.result with _ | _ | pool
      · simp only; exact .inl rfl
      · simp only; exact .inl rfl
      · simp only
        split_ifs
        all_goals first
          | exact .inl rfl
          | exact wv _ (List.length_set ..) _ _
  | fastSign c ts msg y =>
    simp only [State.answer]
    rcases h : s.runs[c]? with _ | a
    · exact .inl rfl
    · simp only
      rcases hk : a.result with _ | _ | pool
      · simp only; exact .inl rfl
      · simp only; exact .inl rfl
      · simp only
        split_ifs
        all_goals first
          | exact .inl rfl
          | exact leaves_weak (Fast.Key.brief_tags _ _ _ _) fun q hq => .inl hq
  | fastNext c r y =>
    simp only [State.answer]
    rcases h1 : s.runs[c]? with _ | a <;> rcases h2 : s.fast.waits.lookup c with _ | k <;> simp only
    all_goals first
      | exact .inl rfl
      | exact leaves_weak (Fast.Key.brief_tags _ _ _ _) fun q hq => .inl hq
theorem plain_mode' (U : Above G) (stop : Bool) (aim : Aim G) (k : ℕ) : (mode' Task.plan U stop aim k).Plain :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, rfl, rfl⟩
theorem after_step (aim : Aim G) (y : OnlineMove G) (w : World G) (s : (later G g).σ) :
    ∀ r ∈ (step Task.plan (mode' Task.plan (later G g) true aim G.maxRuns) (.online y) (w, s)).support,
      r.2.1 = w ∧ r.2.2.2 = s.2 ∧ (r.2.2.1.tags = s.1.tags ∨ ∃ (D : Transcript G) (e : Party G × (Party G → Vals)),
        newDig s.1 y = some D ∧ r.2.2.1.tags = (e.1, D, e.2) :: s.1.tags) := by
  intro r hr
  rw [(parts G).1 _ _ _ w s (plain_mode' _ _ _ _), PMF.mem_support_bind_iff] at hr
  obtain ⟨A, hA, hr⟩ := hr
  have hA' : A = .late y id := (PMF.mem_support_pure_iff _ _).1 hA
  subst hA'
  simp only [MoveOutcome.rest, later, PMF.map_comp] at hr
  have hr' : r ∈ (PMF.map ((fun r => (id r.1, w, r.2)) ∘ fun r => (r.1, r.2, s.2))
      (fixed g (State.answer realHooks y s.1))).support := hr
  rw [PMF.mem_support_map_iff] at hr'
  obtain ⟨q, hq, rfl⟩ := hr'
  exact ⟨rfl, rfl, leaves_fixed' g (answer_leaves y s.1) q hq⟩
def aheadEarly {x : Move G} : MoveOutcome x → Prop | .late .. => False | _ => True
theorem land_early (w : World G) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (k : PreCommit G (PrepResult G)) :
    aheadEarly (w.land c r p a k) := by
  cases k <;> trivial
theorem ahead_early (w : World G) (tk : Task G → Party G → Bool) (x : Move G) (hx : ∀ y, x ≠ .online y) :
    ∀ A ∈ (w.ahead tk x).support, aheadEarly A := by
  intro A hA
  cases x with
  | online y => exact absurd rfl (hx y)
  | look => simp only [World.ahead, pmf_pure, PMF.mem_support_pure_iff] at hA; subst hA; trivial
  | start j t =>
    simp only [World.ahead, pmf_pure, PMF.mem_support_pure_iff] at hA; subst hA; split <;> trivial
  | abort c =>
    simp only [World.ahead, pmf_pure, PMF.mem_support_pure_iff] at hA; subst hA; split <;> trivial
  | reply c r p =>
    simp only [World.ahead] at hA
    split at hA
    · rw [pmf_bind, PMF.mem_support_bind_iff] at hA
      obtain ⟨w₁, -, hA⟩ := hA
      split_ifs at hA
      all_goals
        rw [pmf_bind, PMF.mem_support_bind_iff] at hA
        obtain ⟨v, -, hA⟩ := hA
        rw [pmf_pure, PMF.mem_support_pure_iff] at hA
        subst hA
        exact land_early ..
    · simp only [pmf_pure, PMF.mem_support_pure_iff] at hA; subst hA; trivial
    · simp only [pmf_pure, PMF.mem_support_pure_iff] at hA; subst hA; trivial
theorem first_state (aim : Aim G) (w : World G) (a : PrepRun G) (κ : PrepResult G) (s : (later G g).σ) :
    ∀ q ∈ ((mode' Task.plan (later G g) true aim G.maxRuns).firstCommit w a κ s).support, q.2.1 = s.1 := by
  intro q hq
  simp only [mode'] at hq
  split_ifs at hq
  · change q ∈ (PMF.pure ((0 : Party G → OutputShares), (later G g).lose s)).support at hq
    rw [PMF.mem_support_pure_iff] at hq; subst hq; rfl
  · simp only [Above.pick, PMF.mem_support_map_iff] at hq
    obtain ⟨_, _, rfl⟩ := hq
    rfl
  · change q ∈ (PMF.pure ((0 : Party G → OutputShares), s)).support at hq
    rw [PMF.mem_support_pure_iff] at hq; subst hq; rfl
theorem early_step (aim : Aim G) (x : Move G) (hx : ∀ y, x ≠ .online y) (w : World G) (s : (later G g).σ) :
    ∀ r ∈ (step Task.plan (mode' Task.plan (later G g) true aim G.maxRuns) x (w, s)).support,
      (r.2.2.1.tags = s.1.tags ∨ ∃ τ, r.2.2.1.tags = τ :: s.1.tags ∧ τ.2.1.task matches .batch ..) ∧
      (r.2.1.committed = w.committed ∨ ∃ I v, w.committed.lookup I = none ∧ r.2.1.committed = w.committed ++ [(I, v)]) := by
  intro r hr
  rw [(parts G).1 _ _ _ w s (plain_mode' _ _ _ _), PMF.mem_support_bind_iff] at hr
  obtain ⟨A, hA, hr⟩ := hr
  have hA2 : A ∈ ((w.ahead ((later G g).takes · · s) x).map (MoveOutcome.put w.committed)).support := by
    rw [← (parts G).2 w _ x w.committed]; exact hA
  rw [PMF.mem_support_map_iff] at hA2
  obtain ⟨A0, hA0, rfl⟩ := hA2
  have early := ahead_early w _ x hx A0 hA0
  cases A0 with
  | said r' w0 =>
    simp only [MoveOutcome.put, MoveOutcome.rest] at hr
    rw [pmf_pure, PMF.mem_support_pure_iff] at hr
    subst hr
    exact ⟨.inl rfl, .inl rfl⟩
  | late y f => exact early.elim
  | pass w0 a κ f =>
    simp only [MoveOutcome.put, MoveOutcome.rest] at hr
    rcases hrid : a.transcript.sid with _ | I
    · simp only [hrid, Option.elim] at hr
      rw [pmf_pure, PMF.mem_support_pure_iff] at hr
      subst hr
      exact ⟨.inl rfl, .inl rfl⟩
    · simp only [hrid, Option.elim] at hr
      rw [PMF.mem_support_bind_iff] at hr
      obtain ⟨zz, hz, hr⟩ := hr
      rw [PMF.mem_support_map_iff] at hr
      obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨zw, zs, zb⟩ := zz
      obtain ⟨q1, qs, qb⟩ := q
      have hq' : ((q1, qs, qb) : Response G × State G × Bool) ∈ ((fixed g (State.enter realHooks (zw.entryAt I a κ) zs)).map
          fun r => ((r.1, r.2, zb) : Response G × State G × Bool)).support := hq
      rw [PMF.mem_support_map_iff] at hq'
      obtain ⟨q', hq'', e⟩ := hq'
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have tg := leaves_fixed' g (enter_leaves (zw.entryAt I a κ) zs) q' hq''
      have hzz : zs = s.1 ∧ (zw.committed = w.committed ∨
          ∃ v, w.committed.lookup I = none ∧ zw.committed = w.committed ++ [(I, v)]) := by
        split_ifs at hz with hl
        · rw [pmf_pure, PMF.mem_support_pure_iff] at hz
          have e1 : zs = s.1 := congrArg (fun p : World G × State G × Bool => p.2.1) hz
          have e2 := congrArg (fun p : World G × State G × Bool => p.1) hz
          exact ⟨e1, .inl (by simp only at e2; rw [e2])⟩
        · rw [PMF.mem_support_map_iff] at hz
          obtain ⟨t, ht, e⟩ := hz
          have e1 := congrArg (fun p : World G × State G × Bool => p.2.1) e
          have e2 := congrArg (fun p : World G × State G × Bool => p.1) e
          simp only at e1 e2
          refine ⟨?_, .inr ⟨t.1, by rcases h : List.lookup I w.committed with _ | v <;> simp_all, by rw [← e2]; rfl⟩⟩
          rw [← e1]
          exact first_state aim _ a κ s t ht
      refine ⟨?_, ?_⟩
      · rcases tg with e | ⟨hb, τ, e, hτ⟩
        · exact .inl (by rw [e, hzz.1])
        · refine .inr ⟨τ, by rw [e, hzz.1], ?_⟩
          rw [hτ]; exact hb
      · rcases hzz.2 with e | ⟨v, hl, e⟩
        · exact .inl e
        · exact .inr ⟨I, v, hl, e⟩
end Key
end MoulinHelped
