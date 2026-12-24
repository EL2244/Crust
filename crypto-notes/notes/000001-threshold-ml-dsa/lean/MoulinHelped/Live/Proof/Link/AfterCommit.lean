import MoulinHelped.Live.Proof.GoodAttempt
import MoulinHelped.Proof.Blame.LateFrame
open MoulinMajority
open Common.Hop
noncomputable section
namespace MoulinHelped.Live
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Quantum
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (Mid G g)} {s : State G}

theorem settle_plain (w : Bool → X Vals) (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (plainHooks w) c p s = State.settle realHooks c p s := by
  induction p generalizing s with
  | ask x k ih => rw [State.settle, State.settle]; simp only [ih]; rfl
  | _ => rfl
theorem answer_plain (w : Bool → X Vals) (x : OnlineMove G) (s : State G) : State.answer (plainHooks w) x s = State.answer realHooks x s :=
  answer_wide _ _ x s
theorem late_memM {x : OnlineMove G} {r} (hr : r ∈ (step Task.plan (midMode g) (.online x) z).support) :
    ∃ u ∈ (fixed g (State.answer realHooks x z.2.1)).support, r = (u.1, z.1, u.2, z.2.2) := by
  rw [step_after] at hr
  change r ∈ (PMF.map _ ((fixed g (State.answer midHooks x z.2.1)).map _)).support at hr
  rw [answer_plain] at hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hu
  exact ⟨v, hv, rfl⟩
theorem late_eqM {x : OnlineMove G} {r} (hr : r ∈ (step Task.plan (midMode g) (.online x) z).support) (hx : x.Plain := by trivial) :
    r = ((eval g (State.answer realHooks x z.2.1)).1, z.1, (eval g (State.answer realHooks x z.2.1)).2, z.2.2) := by
  obtain ⟨u, hu, rfl⟩ := late_memM hr
  rw [fixed_eval g (noDraw_answer _ _ hx)] at hu
  cases (PMF.mem_support_pure_iff ..).1 hu
  rfl
theorem givesM_after {x : OnlineMove G} {Q : x.Reply → CoordRuns G → St (Mid G g) → Prop}
    (h : Q (eval g (State.answer realHooks x z.2.1)).1 m (z.1, (eval g (State.answer realHooks x z.2.1)).2, z.2.2)) (hx : x.Plain := by trivial) :
    Gives (midMode g) (move (.online x)) m z Q := Gives.move fun r hr => by
  rw [late_eqM hr hx]
  exact h
theorem givesM_oracles {p : X α} (hp : NoDraw p) {Q : α → CoordRuns G → St (Mid G g) → Prop} (h : Q (eval g p) m z) :
    Gives (midMode g) (oracles p) m z Q := by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact h
  | draw => exact hp.elim
  | ask x k ih =>
    intro r hr
    rw [late_eqM hr]
    exact ih _ (hp _) h
theorem givesM_visit {x : Coordinator G (Response G)} {Q : Response G × ℕ × ℕ → CoordRuns G → St (Mid G g) → Prop}
    (h : Gives (midMode g) x m z fun w m₁ z₂ => Q (w, z.1.runs.length, z.2.1.runs.length) { m₁ with
      prep := m₁.prep ++ List.Ico z.1.runs.length z₂.1.runs.length
      online := m₁.online ++ List.Ico z.2.1.runs.length z₂.2.1.runs.length } z₂) :
    Gives (midMode g) (visit x) m z Q := by
  refine Gives.bind (Gives.move fun r hr => Gives.bind (givesM_after (Gives.bind ?_)))
  rw [step_look, PMF.mem_support_pure_iff] at hr
  subst hr
  refine h.mono fun w m₁ z₂ h₂ => Gives.bind (Gives.move fun r hr => Gives.bind (givesM_after (Gives.bind
    (Gives.modify (Gives.pure ?_)))))
  rw [step_look, PMF.mem_support_pure_iff] at hr
  subst hr
  simp only [State.answer, eval_pure, List.length_map]
  exact h₂
theorem enter_evalM {e : Entry G} {r} (h : r ∈ (fixed g (State.enter midHooks e s)).support) :
    ∃ u, r = eval g (State.settle realHooks s.runs.length e.flow (s.add (e.run s u))) := by
  rw [enter_eq, fixed_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨u, -, h⟩ := h
  rw [settle_plain, fixed_eval g (noDraw_settle ..), PMF.mem_support_pure_iff] at h
  exact ⟨u, h⟩
theorem spares_earlyM {x : Move G} {r} (hx : ∀ y, x ≠ .online y) (h : r ∈ (step Task.plan (midMode g) x z).support) (K : ℕ → Prop) :
    z.2.1.Spares K r.2.2.1 := by
  have still (h : Still (g := g) z r.2) : z.2.1.Spares K r.2.2.1 := by rw [h.above]; exact .refl _ _
  cases x with
  | online y => exact absurd rfl (hx y)
  | reply c r' p =>
    refine (mid_reply h).elim (still ·.1) fun ⟨_, _, _, _, h⟩ => ?_
    obtain ⟨u, e⟩ := enter_evalM h.enter
    rw [show r.2.2.1 = _ from congrArg Prod.snd e]
    exact spares_new (spares_add K _) _
  | look => cases (PMF.mem_support_pure_iff ..).1 (step_look (z := z) Task.plan ▸ h); exact .refl _ _
  | abort c =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_stop] at h
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; exact .refl _ _
  | start j t =>
    obtain ⟨x, w', s'⟩ := r
    rw [mem_step, answer_start] at h
    obtain ⟨u, hu, h⟩ := (PMF.mem_support_bind_iff ..).1 h
    cases (PMF.mem_support_pure_iff ..).1 hu
    rw [show s' = z.2 from (Prod.ext_iff.1 ((PMF.mem_support_pure_iff ..).1 h)).2]; exact .refl _ _
theorem spares_freeM (h : Free (midMode g) m z z') : z.2.1.Spares (· ∈ m.online) z'.2.1 := by
  induction h with
  | refl => exact .refl _ _
  | tail _ h ih =>
    obtain ⟨x, hx, y, hy⟩ := h
    refine ih.trans ?_
    by_cases e : ∃ y, x = .online y
    · obtain ⟨x, rfl⟩ := e
      obtain ⟨u, hu, e⟩ := late_memM hy
      rw [show _ = u.2 from congrArg (·.2.2.1) e]
      refine (spares_answer_mem x _ u hu).mono fun c _ hc hn => hx ?_
      cases x <;> first | exact hn.elim | exact hn ▸ hc
    · exact spares_earlyM (fun y e' => e ⟨y, e'⟩) hy _
theorem reached_steadyM : Steady (midMode (G := G) g) Reached := fun x _ hz r hr =>
  Relation.ReflTransGen.tail hz ⟨x, by rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> simp [CoordRuns.Holds], r.1, hr⟩

end MoulinHelped.Live
