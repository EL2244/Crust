import ExactSeeds.SlotRuns.Proof.Plan
import LowerBounds.Exact.Proof.Law
/-! Outside runs both middle games apply the same rule of the ideal engine. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Outer
open Classical Finset Function Common Engine Setup
open ExactSeeds.Proof (hintOf Next host_next)
open LowerBounds.Exact (law)
variable {X : Setup} {μ : X.G.Streams}

theorem coupled_same {α β γ : Type} {Rel : β → γ → Prop} (p : PMF α) {f : α → PMF β} {g : α → PMF γ}
    (h : ∀ a ∈ p.support, Coupled Rel 1 0 (f a) (g a)) : Coupled Rel 1 0 (p.bind f) (p.bind g) := fun F F' h1 hF => by
  rw [mean_bind, mean_bind, one_mul, add_zero]
  exact mean_mono p fun a ha => by simpa using h a ha F F' h1 hF
theorem lawWith_closed {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) (p : Prog Empty (fun _ => Unit) α) (s : σ) :
    lawWith h (p.via (·.elim)) s = (law p).map (·, s) := by
  induction p with
  | ret a => rw [LowerBounds.Exact.law_ret, PMF.pure_map]; rfl
  | draw q k ih => rw [LowerBounds.Exact.law_draw, PMF.map_bind]; exact congrArg q.bind (funext ih)
  | ask x => exact x.elim

/-- The asks that start no run and move none on. -/
def Outside : Protocol.Ask X.Γ.N X.ρ → Prop
  | .start .. | .approved .. | .top _ | .look .. | .reply .. => False
  | _ => True
variable (X) in
/-- The ideal engine as a program. -/
abbrev rule (y : Protocol.Ask X.Γ.N X.ρ) (st : X.St) : Prog Empty (fun _ => Unit) (Protocol.Answer X.ρ × X.St) :=
  Protocol.host (Q₀ := Empty) (R₀ := fun _ => Unit) X.Γ X.ρ X.C X.cap (·.elim) (fun y => pure (X.H y)) X.pk
    (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s) (.inr y) st
theorem engine_leaves {y st} {P : Protocol.Answer X.ρ × X.St → Prop} (h : Leaves P (rule X y st)) :
    ∀ r ∈ (X.engine y st).support, P r := fun r hr => by
  rw [engine, LowerBounds.Exact.law_eq, PMF.mem_support_map_iff] at hr
  obtain ⟨a, ha, rfl⟩ := hr
  exact lawWith_leaves h _ a ha
theorem engine_next {y st} : ∀ r ∈ (X.engine y st).support,
    r.2 = st ∨ Next X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st r.2 :=
  engine_leaves (P := fun r => r.2 = st ∨ Next X.Γ X.C X.cap (hintOf X.Γ X.H X.pk) X.topOf st r.2)
    (host_next X.Γ X.C X.cap (Q₀ := Empty) (R₀ := fun _ => Unit) (·.elim) (H := X.H) X.pk
      (trueValues X.Γ.N X.ρ X.Γ.σ X.A X.s) (fun _ => rfl) (.inr y) st)
theorem go_via {Q : Type} {R : Q → Type} (b r z named h) :
    (trueValues (Q := Q) (R := R) X.Γ.N X.ρ X.Γ.σ X.A X.s).go b r z named h =
      ((trueValues (Q := Empty) (R := fun _ => Unit) X.Γ.N X.ρ X.Γ.σ X.A X.s).go b r z named h).via (·.elim) := by
  simp only [trueValues, several, masks, uniformSlots, via_bind, via_map, via_each, via_sample, via_pure]
/-- The rule of the parties is the rule of the ideal engine, and it neither reads nor writes errors and shown values. -/
theorem boxed_rules {y} (hy : Outside y) (st : X.St) (a b) : (X.boxed μ).rules y { st with errors := a, seen := b } =
    ((fun r => (r.1, { r.2 with errors := a, seen := b })) <$> rule X y st).via (·.elim) := by
  cases y with
  | go c z named =>
    simp only [boxed, memory, Protocol.host]; split
    · split_ifs
      · simp only [go_via (Q := X.Left), map_bind, via_bind, map_pure, via_pure]
      · rfl
    · rfl
  | approve | name | restart => rfl
  | start | approved | top | look | reply => exact hy.elim
  | closeAttempt | drop => simp only [boxed, memory, Protocol.host]; split_ifs <;> rfl
  | spoil => simp only [boxed, memory, Protocol.host]; split <;> rfl
  | join i c =>
    simp only [boxed, memory, Protocol.host]; split
    · rename_i B _
      by_cases h : i ∉ X.C ∧ Protocol.MayJoin X.Γ st i c B.req
      · rw [if_pos h, if_pos (by exact h)]; rfl
      · rw [if_neg h, if_neg (by exact h)]; rfl
    · rfl
  | verdict | closeRun =>
    simp only [boxed, memory, Protocol.host]; split
    · split_ifs <;> rfl
    · rfl
variable (X) in
abbrev leftHost := beside (boxIdeal X.C) (ro X.G.uniform)
variable (X μ) in
abbrev rightHost := beside (X.inner (vaultReal μ)) (ro X.G.uniform)
/-- One draw of the ideal engine serves both games. -/
theorem rules_coupled {y} (hy : Outside y) {st st' : X.St} (same : st = { st' with errors := st.errors, seen := st.seen })
    {β γ : Type} {f : Protocol.Answer X.ρ × X.St → Prog X.Left (Left.Ans X) β}
    {g : Protocol.Answer X.ρ × X.G.Log → Prog X.Right (Right.Ans X) γ} {Rel L T x W T'}
    (h : ∀ r ∈ (X.engine y st').support, Coupled Rel 1 0
      (lawWith (leftHost X) (f (r.1, { r.2 with errors := st.errors, seen := st.seen })) (L, T))
      (lawWith (rightHost X μ) (g (r.1, x)) ((r.2, W), T'))) :
    Coupled Rel 1 0 (lawWith (leftHost X) ((X.boxed μ).rules y st >>= f) (L, T))
      (lawWith (rightHost X μ) (X.revealer.rules y x >>= g) ((st', W), T')) := by
  have e : lawWith (rightHost X μ) (X.revealer.rules y x >>= g) ((st', W), T') =
      (X.engine y st').bind fun r => lawWith (rightHost X μ) (g (r.1, x)) ((r.2, W), T') := by
    show (((X.engine y st').map _).map _).bind _ = _
    rw [PMF.bind_map, PMF.bind_map]; rfl
  rw [e, same, boxed_rules hy, lawWith_seq, lawWith_closed, LowerBounds.Exact.law_map, PMF.bind_map, PMF.bind_map]
  exact coupled_same _ h
end ExactSeeds.SlotRuns.Proof.Outer
