import MoulinHelped.Adaptive.OnBytes.Proof.FastStepDry
/-! # A step of four rounds: half against the game over ideal channels -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Step
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup}

/-- The request or reply that a step of four rounds reads. -/
def rqOf : List ℕ × Bytes ⊕ Broadcast G → Broadcast G | .inl y => { request := y, fast := true } | .inr r => r
/-- The call of the steps. -/
def callOf (c : ℕ) (v : Vals) : List ℕ × Bytes ⊕ Broadcast G → StepCall G | .inl y => .fastSign c y.1 y.2 v | .inr r => .fastNext c r v
/-- What the step does before its first send, if it goes on: the run, the state, the steps, and how its result reads. -/
def pre (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (s : State G) : Option (ℕ × State G × PostCommit G Unit × List (Party G × Task G × ℕ)) :=
  y.elim (fun y => openPre c y.1 y.2 s) fun r => (nextPre c r s).map fun q => (c, q.1, q.2, [])
section
variable [Bad]
/-- The bare step on pad x. -/
def bStep (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (x : Vals) (z : Stand G) : X (Response G × Stand G) :=
  (pre c y z.s).elim (pure (.quiet, z)) fun q => (fun r => (r.1, { z with s := r.2, opened := z.opened ++ q.2.2.2 })) <$> bS q.1 x q.2.2.1 q.2.1
/-- The same over ideal channels. -/
def iStep (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (v : Vals) (z : Stand G) : X (Response G × Stand G) :=
  (pre c y z.s).elim (pure (.quiet, z)) fun q =>
    (fun r => (r.1.1, { z with s := r.1.2, opened := z.opened ++ q.2.2.2, links := r.2 })) <$> iS q.1 v q.2.2.1 q.2.1 z.links
theorem bStep_eq (c y x) (z : Stand G) : fastStep c y x z = @bStep G (Bad.of z.fallen) c y x z := by
  letI := Bad.of z.fallen
  rcases y with ⟨ts, msg⟩ | r
  · simp only [fastStep, bStep, pre, Sum.elim_inl, open_eq]
    rcases openPre c ts msg z.s with _ | q <;> simp only [Option.elim, map_pure, Functor.map_map, List.append_nil, Option.map_some, Option.map_none] <;> rfl
  · simp only [fastStep, bStep, pre, Sum.elim_inr, next_eq]
    rcases nextPre c r z.s with _ | q <;> simp only [Option.elim, map_pure, Functor.map_map, List.append_nil, Option.map_some, Option.map_none] <;> rfl
theorem st_pure {σ α : Type} (a : α) (L : σ) : (pure a : StateT σ X α) L = pure (a, L) := rfl
theorem st_map {σ α β : Type} (f : α → β) (m : StateT σ X α) (L : σ) : (f <$> m) L = (fun p => (f p.1, p.2)) <$> m L := rfl
theorem iStep_sign (c v ts msg) (z : Stand G) : stepI (.fastSign c ts msg v) z = @iStep G (Bad.of z.fallen) c (.inl (ts, msg)) v z := by
  letI := Bad.of z.fallen
  have e : stepI (.fastSign c ts msg v) z = (fun r => (r.1.1.1, { z with s := r.1.2, opened := z.opened ++ r.1.1.2, links := r.2 })) <$>
      State.openFour (ρI.hooks realHooks) c ts msg v z.s z.links := rfl
  rw [e, open_eq]; simp only [iStep, pre, Sum.elim_inl]
  rcases openPre c ts msg z.s with _ | q <;> simp only [Option.elim, st_pure, st_map, map_pure, Functor.map_map, List.append_nil] <;> rfl
theorem iStep_next (c v r) (z : Stand G) : stepI (.fastNext c r v) z = @iStep G (Bad.of z.fallen) c (.inr r) v z := by
  letI := Bad.of z.fallen
  have e : stepI (.fastNext c r v) z = (fun r => (r.1.1, { z with s := r.1.2, links := r.2 })) <$>
      State.answer (ρI.hooks realHooks) (.fastNext c r v) z.s z.links := rfl
  rw [e, next_eq]; simp only [iStep, pre, Sum.elim_inr]
  rcases nextPre c r z.s with _ | q <;> simp only [Option.elim, Option.map_some, Option.map_none, st_pure, st_map, map_pure, Functor.map_map, List.append_nil] <;> rfl
theorem noDraw_bStep (c y x) (z : Stand G) : NoDraw (bStep c y x z) := by
  unfold bStep; rcases pre c y z.s with _ | q
  · trivial
  · exact noDraw_map _ (noDraw_bS q.1 x _ _)
/-- The pad that half draws for link l, on the table T. -/
def padL (F : Finset (Party G)) (l : Link G) (T : Table G) : Vals := padOver l.party (l.task.signers \ F) (fun i => (T l.party i, T i l.party)) .online
theorem fast_core (g : (z : Ora) → z.Ans) (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (v : Vals) (z z' : Stand G) (tabs : Tabs G) (l : Link G)
    (ez : z'.s = z.s) (eo : z'.opened = z.opened) (hc : G.corrupt = z.fallen)
    (h₁ : ∀ q, pre c y z.s = some q → ∃ a, q.2.1.runs[q.1]? = some a ∧ a.party = l.party ∧ a.transcript.task = l.task ∧
      tabs.lookup (padKey l) = z'.links.lookup a.transcript)
    (Φ : Response G × Stand G → Tabs G → ℝ≥0∞) (Φ' : Response G × Stand G → ℝ≥0∞)
    (keep : ∀ r s₂ o, (r matches .sent _ → ∃ T, tabs.lookup (padKey l) = some T) → Φ (r, { z with s := s₂, opened := o }) tabs ≤ Φ' (r, { z' with s := s₂, opened := o }))
    (grow : ∀ π r s₂ o d, (∃ q a, pre c y z.s = some q ∧ q.2.1.runs[q.1]? = some a ∧ a.transcript = d) → r matches .sent _ →
      z'.links.lookup d = none → tabs.lookup (padKey l) = none →
      Φ (r, { z with s := s₂, opened := o }) ((padKey l, π) :: tabs) ≤ Φ' (r, { z' with s := s₂, opened := o, links := z'.links ++ [(d, π)] })) :
    (if Sent (eval g (bStep c y 0 z)) then
      match tabs.lookup (padKey l) with
      | some T => Φ (eval g (bStep c y (padL z.fallen l T + v) z)) tabs
      | none => avg (unif (Table G)) fun T => Φ (eval g (bStep c y (padL z.fallen l T + v) z)) ((padKey l, T) :: tabs)
    else Φ (eval g (bStep c y (0 + v) z)) tabs) ≤ avg (fixed g (iStep c y v z')) Φ' := by
  unfold bStep iStep
  rw [ez]
  rcases hp : pre c y z.s with _ | q
  · simp only [Option.elim, eval_pure, Sent, zero_add, fixed_pure, avg_pure, Bool.false_eq_true, if_false]
    have k := keep .quiet z.s z.opened nofun
    have e2 : ({ z' with s := z.s, opened := z.opened } : Stand G) = z' := by rw [← ez, ← eo]
    rw [e2] at k; exact k
  obtain ⟨a, ha, e1, e2, e3⟩ := h₁ q hp
  simp only [Option.elim, eval_map, fixed_map, avg_map]
  have pad (T : Table G) : padL z.fallen l T = padOn T a := by simp only [padL, padOn, padAmong, e1, e2, hc]
  have sent (x) : Sent ((fun r : Response G × State G => (r.1, { z with s := r.2, opened := z.opened ++ q.2.2.2 })) (eval g (bS q.1 x q.2.2.1 q.2.1))) ↔
      Sent (eval g (bS q.1 x q.2.2.1 q.2.1)) := Iff.rfl
  simp only [sent, pad, e3, zero_add]
  refine settle_le g q.1 v a z'.links q.2.2.1 q.2.1 ha (fun t r => Φ (r.1, { z with s := r.2, opened := z.opened ++ q.2.2.2 }) t)
    (fun p => Φ' (p.1.1, { z' with s := p.1.2, opened := z'.opened ++ q.2.2.2, links := p.2 })) tabs (fun π => (padKey l, π) :: tabs)
    (fun r => ?_) (fun π r hs e => ?_)
  · intro hs
    have := keep r.1 r.2 (z.opened ++ q.2.2.2) fun u => by rw [e3]; exact hs u
    rw [eo]; simpa using this
  · have := grow π r.1 r.2 (z.opened ++ q.2.2.2) a.transcript ⟨q, a, hp, ha, rfl⟩ hs e (e3.trans e); rw [eo]; simpa using this
end
end MoulinHelped.Adaptive.OnBytes.Linking.Step
