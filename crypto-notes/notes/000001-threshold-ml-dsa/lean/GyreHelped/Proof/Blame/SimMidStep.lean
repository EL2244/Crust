import GyreHelped.Proof.Blame.SimDefs
/-! # Public blame, simulation: two engines related by a kernel on their own states

The parties' code reads an engine only where it loads a batch, prepares an attempt, sends a message or accepts a sum. If a
kernel from one engine's states to laws of another's commutes with each of these calls, as the step makes them, then it
commutes with the step. -/
noncomputable section
namespace GyreHelped.Blame
open Classical Finset Function Common
open LowerBounds.Exact (law Plain)
open scoped BigOperators ENNReal

variable {N r : ℕ}

section Calls
variable {σ τ α β : Type} (κ : τ → PMF σ)

/-- A call of one engine from a state drawn from `κ e'` has the law of the other's call from `e'`, with a state drawn from
`κ` after it. -/
def KCall (p : σ → Plain (α × σ)) (p' : Plain (α × τ)) (e' : τ) : Prop :=
  (κ e').bind (fun e => law (p e)) = (law p').bind fun v => (κ v.2).map (v.1, ·)

/-- The same for a step of the parties, whose state holds the engine's beside the batches. -/
def KStep (f : σ → Plain (β × (State N r × σ))) (f' : Plain (β × (State N r × τ))) (e' : τ) : Prop :=
  (κ e').bind (fun e => law (f e)) = (law f').bind fun v => (κ v.2.2).map fun e => (v.1, v.2.1, e)

variable {κ}

theorem KStep.pure (v : β) (st : State N r) (e' : τ) : KStep κ (fun e => pure (v, st, e)) (pure (v, st, e')) e' := by
  unfold KStep
  simp only [LowerBounds.Exact.law_pure, PMF.pure_bind]; rfl

theorem KStep.law {p p' : Plain α} (hp : law p = law p') {f : σ → α → Plain (β × (State N r × σ))}
    {f' : α → Plain (β × (State N r × τ))} {e' : τ} (h : ∀ a, KStep κ (fun e => f e a) (f' a) e') :
    KStep κ (fun e => p >>= f e) (p' >>= f') e' := by
  unfold KStep at h ⊢
  simp only [LowerBounds.Exact.law_bind, PMF.bind_bind, hp]
  rw [PMF.bind_comm]
  exact congrArg _ (funext h)

theorem KStep.same (p : Plain α) {f : σ → α → Plain (β × (State N r × σ))}
    {f' : α → Plain (β × (State N r × τ))} {e' : τ} (h : ∀ a, KStep κ (fun e => f e a) (f' a) e') :
    KStep κ (fun e => p >>= f e) (p >>= f') e' := KStep.law rfl h

theorem KStep.call {p : σ → Plain (α × σ)} {p' : Plain (α × τ)} {e' : τ} (hp : KCall κ p p' e')
    {f : α × σ → Plain (β × (State N r × σ))} {f' : α × τ → Plain (β × (State N r × τ))}
    (h : ∀ a e'', (a, e'') ∈ (LowerBounds.Exact.law p').support → KStep κ (fun e => f (a, e)) (f' (a, e'')) e'') :
    KStep κ (fun e => p e >>= f) (p' >>= f') e' := by
  unfold KStep at h ⊢
  unfold KCall at hp
  simp only [LowerBounds.Exact.law_bind]
  rw [← PMF.bind_bind, hp, PMF.bind_bind, PMF.bind_bind]
  refine bind_congr_support _ fun v hv => ?_
  rw [PMF.bind_map]
  exact h v.1 v.2 hv

theorem KStep.ite {c : σ → Prop} {c' : Prop} [∀ e, Decidable (c e)] [Decidable c'] {e' : τ}
    (hc : ∀ e ∈ (κ e').support, c e ↔ c') {f g : σ → Plain (β × (State N r × σ))}
    {f' g' : Plain (β × (State N r × τ))} (hf : c' → KStep κ f f' e') (hg : ¬ c' → KStep κ g g' e') :
    KStep κ (fun e => if c e then f e else g e) (if c' then f' else g') e' := by
  by_cases h : c'
  · rw [if_pos h]
    refine Eq.trans (bind_congr_support _ fun e he => ?_) (hf h)
    simp only [if_pos ((hc e he).2 h)]
  · rw [if_neg h]
    refine Eq.trans (bind_congr_support _ fun e he => ?_) (hg h)
    simp only [if_neg fun h' => h ((hc e he).1 h')]
end Calls

attribute [local irreducible] KStep KCall

section Step
variable {σ τ Q₀ : Type} {R₀ : Q₀ → Type} (up : (y : Q₀) → Plain (R₀ y)) (Γ : Setting N)
  (E : Engine Empty (fun _ => Unit) N r σ) (E' : Engine Empty (fun _ => Unit) N r τ) (κ : τ → PMF σ)

/-- The engine calls that the parties can make from the batches `st` commute with the kernel at `e'`. -/
structure CallsOK (st : State N r) (e' : τ) : Prop where
  load : ∀ S sg co, law (E.load S sg co) = law (E'.load S sg co)
  accepts : ∀ id row M, ∀ e ∈ (κ e').support, E.accepts id row M e ↔ E'.accepts id row M e'
  prepare : ∀ b B d sg co, st[b]? = some B →
    KCall κ (fun e => E.prepare (b, B.attempts.length) B d sg co e) (E'.prepare (b, B.attempts.length) B d sg co e') e'
  first : ∀ b a B t j β, find st b a = some (B, t) → j ∈ B.S \ Γ.C → t.under j = none →
    KCall κ (fun e => E.send (b, a) B t j .digits β 0 e) (E'.send (b, a) B t j .digits β 0 e') e'
  second : ∀ b a B t i β M, find st b a = some (B, t) → t.under i = some β → t.took i .digits = none →
    E'.accepts (b, a) .digits M e' →
    KCall κ (fun e => E.send (b, a) B (t.take i .digits M) i .nonce β.msg ((t.take i .digits M).chalOf Γ i) e)
      (E'.send (b, a) B (t.take i .digits M) i .nonce β.msg ((t.take i .digits M).chalOf Γ i) e') e'
  rounding : ∀ id B t j msg c e'', KCall κ (fun e => E.send id B t j .rounding msg c e) (E'.send id B t j .rounding msg c e'') e''
  mask : ∀ id B t j msg c, KCall κ (fun e => E.send id B t j .mask msg c e) (E'.send id B t j .mask msg c e') e'

variable {Γ E E' κ}

/-- **A step of the parties commutes with a kernel that each of its engine calls commutes with.** -/
theorem parties_kstep {st : State N r} {e' : τ} (h : CallsOK Γ E E' κ st e') (x : Q₀ ⊕ Ask N r) :
    KStep κ (fun e => parties up Γ E x (st, e)) (parties up Γ E' x (st, e')) e' := by
  rcases x with y | x
  · simp only [parties, ← bind_pure_comp]
    exact KStep.same _ fun a => KStep.pure a st e'
  cases x with
  | batch S honest sg co =>
    simp only [parties]
    split
    · exact KStep.pure _ st e'
    · refine KStep.same _ fun sg₀ => KStep.same _ fun co₀ => KStep.law (h.load _ _ _) fun pub => ?_
      exact KStep.pure _ _ e'
  | prepare b d sg co =>
    simp only [parties]
    split
    · rename_i B hb
      split
      · refine KStep.same _ fun sg₀ => KStep.same _ fun co₀ => ?_
        refine KStep.call (h.prepare b B d _ _ hb) fun pub e'' _ => ?_
        dsimp only
        exact KStep.pure _ _ e''
      · exact KStep.pure _ st e'
    · exact KStep.pure _ st e'
  | request b β =>
    simp only [parties]
    split
    · split <;> exact KStep.pure _ _ e'
    · exact KStep.pure _ st e'
  | bind b j β =>
    simp only [parties]
    split
    · split <;> exact KStep.pure _ _ e'
    · exact KStep.pure _ st e'
  | start b a β =>
    simp only [parties]
    split
    · split <;> exact KStep.pure _ _ e'
    · exact KStep.pure _ st e'
  | first b a j =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · rename_i β _
        split
        · rename_i hc
          refine KStep.call (h.first b a B t j β.msg hf hc.1 hc.2.2.1) fun m e'' _ => ?_
          dsimp only
          exact KStep.pure _ _ e''
        · exact KStep.pure _ st e'
      · exact KStep.pure _ st e'
    · exact KStep.pure _ st e'
  | second b a i s₁ =>
    simp only [parties]
    split
    · rename_i B t hf
      split
      · rename_i β s hu _
        split
        · rename_i hc
          refine KStep.ite (fun e he => and_congr_right fun _ => h.accepts _ _ _ e he) (fun hp => ?_)
            fun _ => KStep.pure _ _ e'
          refine KStep.call (h.second b a B t i β s.1 hf hu hc.2 hp.2) fun m₂ e₂ _ => ?_
          dsimp only
          refine KStep.call (h.rounding _ _ _ _ _ _ e₂) fun m₃ e₃ _ => ?_
          dsimp only
          exact KStep.pure _ _ e₃
        · exact KStep.pure _ st e'
      · exact KStep.pure _ st e'
    · exact KStep.pure _ st e'
  | third b a i s₂ s₃ =>
    simp only [parties]
    split
    · split
      · split
        · refine KStep.ite (fun e he => and_congr_right fun _ => and_congr_right fun _ =>
            and_congr (h.accepts _ _ _ e he) (h.accepts _ _ _ e he)) (fun _ => ?_) fun _ => KStep.pure _ _ e'
          split
          · refine KStep.call (h.mask _ _ _ _ _ _) fun m e'' _ => ?_
            dsimp only
            exact KStep.pure _ _ e''
          · exact KStep.pure _ _ e'
        · exact KStep.pure _ st e'
      · exact KStep.pure _ st e'
    · exact KStep.pure _ st e'
  | fourth b a i s₄ =>
    simp only [parties]
    split
    · split
      · split
        · exact KStep.ite (fun e he => and_congr_right fun _ => h.accepts _ _ _ e he) (fun _ => KStep.pure _ _ e')
            fun _ => KStep.pure _ _ e'
        · exact KStep.pure _ st e'
      · exact KStep.pure _ st e'
    · exact KStep.pure _ st e'
  | deliver b a row j m =>
    simp only [parties]
    split
    · split
      · split
        · split <;> exact KStep.pure _ _ e'
        · exact KStep.pure _ st e'
      · exact KStep.pure _ st e'
    · exact KStep.pure _ st e'

/-- **Runs of the parties on two engines related by a kernel**, on the states of an invariant of the second run. -/
theorem mean_engines {α : Type} (Inv : State N r × τ → Prop)
    (keep : ∀ x z, Inv z → ∀ v ∈ (law (parties up Γ E' x z)).support, Inv v.2)
    (ok : ∀ z, Inv z → CallsOK Γ E E' κ z.1 z.2)
    (p : Prog (Q₀ ⊕ Ask N r) (Two R₀ Ask.Reply) α) {st : State N r} {e' : τ} (hz : Inv (st, e')) {e : σ}
    (he : κ e' = PMF.pure e) (g : α → State N r → ℝ≥0∞) :
    mean (lawWith (fun x z => law (parties up Γ E x z)) p (st, e)) (fun v => g v.1 v.2.1) =
      mean (lawWith (fun x z => law (parties up Γ E' x z)) p (st, e')) fun v => g v.1 v.2.1 := by
  have := Layer.mean_lawWith_kernel (h := fun x z => law (parties up Γ E x z)) (h' := fun x z => law (parties up Γ E' x z))
    (fun z : State N r × τ => (κ z.2).map (z.1, ·)) Inv keep (fun x z hz => by
      have hk := parties_kstep up (ok z hz) x
      unfold KStep at hk
      rw [PMF.bind_map]
      refine hk.trans (congrArg _ (funext fun v => ?_))
      rw [PMF.map_comp]; rfl) p hz (fun v => g v.1 v.2.1)
  simp only [he, PMF.pure_map, mean_pure, mean_map, mean_const] at this
  exact this
end Step

end GyreHelped.Blame
