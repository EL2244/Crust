import ExactSeeds.Robust.Proof.StepPlainGood
import LowerBounds.Exact.Proof.Law
/-! Outside runs both middle games apply the same rule of the ideal engine. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Outer
open Classical Finset Function Common Engine Setup
open LowerBounds.Exact (law)
variable {X : Setup} {μ : X.G.Streams}

theorem lawWith_closed {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Empty (fun _ => Unit) α) (s : σ) :
    lawWith h (p.via (·.elim)) s = (law p).map (·, s) := by
  induction p with
  | ret a => rw [LowerBounds.Exact.law_ret, PMF.pure_map]; rfl
  | draw q k ih => rw [LowerBounds.Exact.law_draw, PMF.map_bind]; exact congrArg q.bind (funext ih)
  | ask x => exact x.elim

/-- The asks that start no run, move none on and show no value of a run. -/
def Outside : Robust.Ask X.Γ X.ρ → Prop
  | .start .. | .top _ | .look .. | .reply .. | .audited .. => False
  | _ => True
variable (X) in
/-- The ideal engine as a program. -/
abbrev rule (y : Robust.Ask X.Γ X.ρ) (st : X.St) : Prog Empty (fun _ => Unit) (Robust.Answer X.ρ × X.St) :=
  host (Q₀ := Empty) (R₀ := fun _ => Unit) X.Γ X.ρ X.C X.cap (·.elim) (fun y => pure (X.H y)) X.pk
    (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s) (.inr y) st
theorem engine_leaves {y st} {P : Robust.Answer X.ρ × X.St → Prop} (h : Leaves P (rule X y st)) :
    ∀ r ∈ (X.engine y st).support, P r := fun r hr => by
  rw [engine, LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  exact lawWith_leaves h _ a ha
theorem engine_next {y st} : ∀ r ∈ (X.engine y st).support, r.2 = st ∨ Next X.C X.cap (hintOf X.H X.pk) X.topOf st r.2 :=
  engine_leaves (P := fun r => r.2 = st ∨ Next X.C X.cap (hintOf X.H X.pk) X.topOf st r.2)
    (host_next X.C X.cap (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (H := X.H) X.pk
      (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s) (fun _ => rfl) (.inr y) st)
theorem go_via {Q : Type} {R : Q → Type} (b r z named h) :
    (trueValues (Q := Q) (R := R) X.Γ.N X.ρ X.Γ.σ X.A X.s).go b r z named h =
      ((trueValues (Q := Empty) (R := fun _ => Unit) X.Γ.N X.ρ X.Γ.σ X.A X.s).go b r z named h).via (·.elim) := by
  simp only [trueValues, several, masks, uniformSlots, ExactSeeds.masks, via_bind, via_map, via_each, via_sample, via_pure]
/-- The rule of the parties is the rule of the ideal engine, and it neither reads nor writes errors and shown values. -/
theorem memory_rules {Q : Type} {R : Q → Type} {y} (hy : Outside y) (st : X.St) (a b) :
    memory (G := X.G) (R := R) X.ρ X.cap (fun y => pure (X.H y)) X.a X.s y { st with errors := a, seen := b } =
      ((fun r => (r.1, { r.2 with errors := a, seen := b })) <$> rule X y st).via (·.elim) := by
  cases y with
  | go c z named =>
    simp only [memory, host]; split
    · split_ifs
      · simp only [go_via (Q := Q), map_bind, via_bind, map_pure, via_pure]
      · rfl
    · rfl
  | approve | name | restart => rfl
  | start | top | look | reply | audited => exact hy.elim
  | closeAttempt | drop | audit => simp only [memory, host]; split_ifs <;> rfl
  | spoil => simp only [memory, host]; split <;> rfl
  | join i c =>
    simp only [memory, host]; split
    · rename_i B _
      by_cases h : i ∉ X.C ∧ MayJoin st i c B.req
      · rw [if_pos h, if_pos (by exact h)]; rfl
      · rw [if_neg h, if_neg (by exact h)]; rfl
    · rfl
  | verdict | closeRun =>
    simp only [memory, host]; split
    · split_ifs <;> rfl
    · rfl
/-- One draw of the ideal engine serves both games. -/
theorem rules_coupled {z} (hz : Outside z) {y : X.Party} {st' : X.St}
    (same : y.1.1 = { st' with errors := y.1.1.errors, seen := y.1.1.seen })
    {β γ : Type} {f : Robust.Answer X.ρ × X.Party → Prog X.Left (Left.Ans X) β}
    {g : Robust.Answer X.ρ × X.G.Log → Prog X.Right (Right.Ans X) γ} {Rel L T x W T'}
    (h : ∀ r ∈ (X.engine z st').support, Coupled Rel 1 0
      (lawWith X.leftHost (f (r.1, ({ r.2 with errors := y.1.1.errors, seen := y.1.1.seen }, y.1.2), y.2)) (L, T))
      (lawWith (X.rightHost μ) (g (r.1, x)) ((r.2, W), T'))) :
    Coupled Rel 1 0 (lawWith X.leftHost ((X.boxed μ).rules z y >>= f) (L, T))
      (lawWith (X.rightHost μ) (X.revealer.rules z x >>= g) ((st', W), T')) := by
  have e : lawWith (X.rightHost μ) (X.revealer.rules z x >>= g) ((st', W), T') =
      (X.engine z st').bind fun r => lawWith (X.rightHost μ) (g (r.1, x)) ((r.2, W), T') := by
    show (((X.engine z st').map _).map _).bind _ = _
    rw [PMF.bind_map, PMF.bind_map]; rfl
  have e' : (X.boxed μ).rules z y = ((fun r => (r.1, ({ r.2 with errors := y.1.1.errors, seen := y.1.1.seen }, y.1.2), y.2)) <$>
      rule X z st').via (·.elim) := by
    show _ <$> _ <$> memory (G := X.G) X.ρ X.cap (fun y => pure (X.H y)) X.a X.s z y.1.1 = _
    rw [same, memory_rules hz]
    simp only [via_map, Functor.map_map]
  rw [e, e', lawWith_seq, lawWith_closed, LowerBounds.Exact.law_map, PMF.bind_map, PMF.bind_map]
  exact coupled_same _ h
end ExactSeeds.Robust.Proof.Outer
