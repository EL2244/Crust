import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Blame.Gather
open Common.Hop
noncomputable section
namespace MoulinHelped
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {g : Oracles} {m m' : CoordRuns G} {z z' : St (later G g)} {s s' : State G}

def State.served (s : State G) (a : OnlineRun G) : (x : Ask) → x.Ans → State G
  | .spend key _ msg, mu => { s with sessions := (key.keyNo, a.transcript, msg, mu) :: s.sessions }
  | .store key share, _ => { s with stored := (a.party, key, share a.own.2) :: s.stored }
  | .report key, _ => { s with reports := (a.party, key) :: s.reports }
  | _, _ => s
theorem serve_eq (a : OnlineRun G) (x : Ask) : s.serve a x = (fun y => (y, s.served a x y)) <$> x.code := by
  cases x <;> simp only [State.serve, Ask.code, State.served, Functor.map_map] <;> rfl
theorem noDraw_steer' {Z : Type} {V : Z → Type} {H : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (H y)) (r : Row) (A : Mat)
    (mu : Bytes) (y : Option Digits) : NoDraw (y.elim (pure none) (pickOffset r H A mu)) := by
  have h' {n : ℕ} {β : Type} (f : Out → β) (u : Fin n → Bytes) : NoDraw (each n fun j => f <$> H (u j)) :=
    noDraw_each fun j => noDraw_map f (h _)
  have k {n : ℕ} {α β γ : Type} (p : Prog Z V α) (f : Out → β) (u : α → Fin n → Bytes) (φ : α → (Fin n → β) → γ) (hp : NoDraw p) :
      NoDraw (p >>= fun a => (each n fun j => f <$> H (u a j)) >>= fun c => pure (φ a c)) :=
    noDraw_bind hp fun a => noDraw_bind (h' f (u a)) fun _ => trivial
  rcases y with _ | y
  · exact trivial
  · rw [Option.elim]
    unfold pickOffset
    exact k _ _ (fun a => a) _ (h' _ _)
theorem noDraw_code (x : Ask) : NoDraw x.code := by
  have h (y : Bytes) : NoDraw (hash y) := noDraw_call _
  cases x with
  | matrix => exact noDraw_call _
  | weights => exact noDraw_call _
  | spend => exact noDraw_bind (noDraw_map _ (h _)) fun _ => noDraw_map _ (h _)
  | offsets r A mu wt => rw [Ask.code]; exact noDraw_map _ (noDraw_each fun τ => noDraw_steer' h r A mu (wt τ))
  | store => exact noDraw_pure _
  | report => exact noDraw_pure _
theorem noDraw_serve' (a : OnlineRun G) (x : Ask) : NoDraw (s.serve a x) := serve_eq a x ▸ noDraw_map _ (noDraw_code x)
theorem eval_serve (a : OnlineRun G) (x : Ask) : eval g (s.serve a x) = (x.at g, s.served a x (x.at g)) := by
  rw [serve_eq, eval_map]; rfl
theorem noDraw_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : NoDraw (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done b => exact noDraw_pure _
  | fail => exact noDraw_pure _
  | send f k => rw [State.settle]; cases s.runs[c]? <;> exact noDraw_pure _
  | ask x k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact noDraw_pure _
    | some a => exact noDraw_bind (noDraw_serve' a x) fun y => ih _ _
theorem noDraw_peek (a : OnlineRun G) (s : State G) (p : PostCommit G Unit) : NoDraw (State.peek realHooks a s p) := by
  induction p with
  | ask z k ih => rw [State.peek]; exact noDraw_bind (noDraw_serve' a z) fun y => ih _
  | _ => exact noDraw_pure _
def OnlineMove.Plain : OnlineMove G → Prop | .fastSign .. | .fastNext .. => False | _ => True
theorem noDraw_answer (x : OnlineMove G) (s : State G) (hx : x.Plain := by trivial) : NoDraw (State.answer realHooks x s) := by
  cases x with
  | ora z => exact noDraw_map _ (noDraw_call _)
  | look => exact noDraw_pure _
  | next c r p =>
    simp only [State.answer]
    split
    · split
      · rename_i y _
        cases y with
        | inl x => exact noDraw_pure _
        | inr q => exact noDraw_settle ..
      · exact noDraw_pure _
    · exact noDraw_pure _
  | sign c ts msg =>
    simp only [State.answer]
    split
    · split
      · split_ifs
        all_goals first | exact noDraw_settle .. | exact noDraw_pure _
      · exact noDraw_pure _
    · exact noDraw_pure _
  | fastSign => exact False.elim hx
  | fastNext => exact False.elim hx
  | peek c r =>
    simp only [State.answer]
    split
    exacts [noDraw_map _ (noDraw_peek ..), noDraw_pure _]

def State.Grows (s s' : State G) : Prop := s.tags ⊆ s'.tags ∧ s.stored ⊆ s'.stored ∧ s.runs.length ≤ s'.runs.length
theorem State.Grows.refl (s : State G) : s.Grows s := ⟨List.Subset.refl _, List.Subset.refl _, le_rfl⟩
theorem State.Grows.trans {s'' : State G} (h : s.Grows s') (h' : s'.Grows s'') : s.Grows s'' :=
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2.1 h'.2.1, h.2.2.trans h'.2.2⟩
theorem served_spec (a : OnlineRun G) (x : Ask) (y : x.Ans) : (s.served a x y).runs = s.runs ∧ s.Grows (s.served a x y) := by
  cases x <;> first | exact ⟨rfl, .refl _⟩ | exact ⟨rfl, List.Subset.refl _, List.subset_cons_self _ _, le_rfl⟩
theorem settle_frame (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) : let r := eval g (State.settle realHooks c p s)
    s.Grows r.2 ∧ r.2.runs.length = s.runs.length ∧ ∀ c' ≠ c, r.2.runs[c']? = s.runs[c']? := by
  induction p generalizing s with
  | done b => exact ⟨⟨List.Subset.refl _, List.Subset.refl _, (List.length_modify ..).ge⟩, List.length_modify ..,
      fun c' h => List.getElem?_modify_ne _ _ h.symm⟩
  | fail => exact ⟨.refl _, rfl, fun _ _ => rfl⟩
  | send f k =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact ⟨.refl _, rfl, fun _ _ => rfl⟩
    | some a =>
      refine ⟨⟨?_, List.Subset.refl _, List.length_set.ge⟩, List.length_set, fun c' h => List.getElem?_set_ne h.symm⟩
      change s.tags ⊆ ite _ _ _
      split_ifs
      · exact List.subset_cons_self _ _
      · exact List.Subset.refl _
  | ask x k ih =>
    rw [State.settle]
    cases s.runs[c]? with
    | none => exact ⟨.refl _, rfl, fun _ _ => rfl⟩
    | some a =>
      simp only [Option.elim, realHooks, id, eval_bind, eval_serve]
      obtain ⟨h1, h2, h3⟩ := ih (x.at g) (s.served a x (x.at g))
      obtain ⟨e1, e2⟩ := served_spec (s := s) a x (x.at g)
      exact ⟨e2.trans h1, by rw [← e1]; exact h2, fun c' h => by rw [← e1]; exact h3 c' h⟩
theorem settle_spec {c : ℕ} {a : OnlineRun G} {o : Party G → OutputShares} (p : PostCommit G (Option ReadyBatch)) (ha : s.runs[c]? = some a)
    (kept : a.result = none) (ho : a.own.2 = o a.party) (hc : c ∈ m.online) : let r := eval g (State.settle realHooks c p s)
    Settled o a.transcript a.party c (p.run g) r.1 m r.2 := by
  induction p generalizing s with
  | done b =>
    refine ⟨hc, a.ready b, (List.getElem?_modify_eq ..).trans (by rw [ha]; rfl), rfl, rfl, ?_, ?_, ?_⟩
    · cases b <;> simp [OnlineRun.ready, PostCommit.points, PartySteps.run, ho]
    · simp only [State.settle, eval_pure, ha, Option.elim, OnlineRun.deposit]
      cases b <;> simp [OnlineRun.ready, PostCommit.points, ho]
    · cases b <;> rfl
  | fail => exact ⟨hc, a, ha, rfl, rfl, ho, rfl, kept⟩
  | send f k =>
    simp only [State.settle, ha, Option.elim, realHooks, pure_bind, Option.getD_some, eval_pure, Run.send, PartySteps.run]
    refine ⟨hc, _, List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1, rfl, rfl, ho, by rw [ho], by rw [ho]; rfl, rfl, kept,
      fun h => ?_⟩
    simp [h, ho]
  | ask x k ih =>
    simp only [State.settle, ha, Option.elim, realHooks, id, eval_bind, eval_serve, PartySteps.run]
    exact ih (x.at g) (by rw [(served_spec a x _).1]; exact ha)

theorem step_late (x : OnlineMove G) (hx : x.Plain := by trivial) : step Task.plan (strict G g) (.online x) z =
    PMF.pure ((eval g (State.answer realHooks x z.2.1)).1, z.1, (eval g (State.answer realHooks x z.2.1)).2, z.2.2) := by
  rw [step_after]
  change PMF.map _ ((fixed g (State.answer realHooks x z.2.1)).map _) = _
  rw [fixed_eval g (noDraw_answer x z.2.1 hx)]
  exact (congrArg _ (PMF.pure_map _ _)).trans (PMF.pure_map _ _)
theorem late_eq {x : OnlineMove G} {r} (hr : r ∈ (step Task.plan (strict G g) (.online x) z).support) (hx : x.Plain := by trivial) :
    r = ((eval g (State.answer realHooks x z.2.1)).1, z.1, (eval g (State.answer realHooks x z.2.1)).2, z.2.2) :=
  (PMF.mem_support_pure_iff ..).1 (step_late (z := z) x hx ▸ hr)
theorem Gives.after {x : OnlineMove G} {Q : x.Reply → CoordRuns G → St (later G g) → Prop}
    (h : Q (eval g (State.answer realHooks x z.2.1)).1 m (z.1, (eval g (State.answer realHooks x z.2.1)).2, z.2.2)) (hx : x.Plain := by trivial) :
    Gives (strict G g) (MoulinHelped.move (.online x)) m z Q := Gives.move fun r hr => by
  rw [late_eq hr hx]
  exact h
theorem late_mem {x : OnlineMove G} {r} (hr : r ∈ (step Task.plan (strict G g) (.online x) z).support) :
    ∃ u ∈ (fixed g (State.answer realHooks x z.2.1)).support, r = (u.1, z.1, u.2, z.2.2) := by
  rw [step_after] at hr
  change r ∈ (PMF.map _ ((fixed g (State.answer realHooks x z.2.1)).map _)).support at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  exact ⟨u, hu, rfl⟩
theorem Gives.after_mem {x : OnlineMove G} {Q : x.Reply → CoordRuns G → St (later G g) → Prop}
    (h : ∀ u ∈ (fixed g (State.answer realHooks x z.2.1)).support, Q u.1 m (z.1, u.2, z.2.2)) :
    Gives (strict G g) (MoulinHelped.move (.online x)) m z Q := Gives.move fun r hr => by
  obtain ⟨u, hu, rfl⟩ := late_mem hr
  exact h u hu
theorem Gives.oracles_eval {p : X α} (hp : NoDraw p) {Q : α → CoordRuns G → St (later G g) → Prop} (h : Q (eval g p) m z) :
    Gives (strict G g) (MoulinHelped.oracles p) m z Q := by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact h
  | draw => exact hp.elim
  | ask x k ih =>
    intro r hr
    rw [late_eq hr]
    exact ih _ (hp _) h
theorem Gives.visit_late {x : Coordinator G (Response G)} {Q : Response G × ℕ × ℕ → CoordRuns G → St (later G g) → Prop}
    (h : Gives (strict G g) x m z fun w m₁ z₂ => Q (w, z.1.runs.length, z.2.1.runs.length) { m₁ with
      prep := m₁.prep ++ List.Ico z.1.runs.length z₂.1.runs.length
      online := m₁.online ++ List.Ico z.2.1.runs.length z₂.2.1.runs.length } z₂) :
    Gives (strict G g) (MoulinHelped.visit x) m z Q := by
  refine Gives.bind (Gives.move fun r hr => Gives.bind (Gives.after (Gives.bind ?_)))
  rw [step_look, PMF.mem_support_pure_iff] at hr
  subst hr
  refine h.mono fun w m₁ z₂ h₂ => Gives.bind (Gives.move fun r hr => Gives.bind (Gives.after (Gives.bind
    (Gives.modify (Gives.pure ?_)))))
  rw [step_look, PMF.mem_support_pure_iff] at hr
  subst hr
  simp only [State.answer, eval_pure, List.length_map]
  exact h₂
end MoulinHelped
