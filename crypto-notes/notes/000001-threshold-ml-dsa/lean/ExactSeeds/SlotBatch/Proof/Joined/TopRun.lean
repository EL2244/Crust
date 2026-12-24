import ExactSeeds.SlotBatch.Proof.Joined.Rel
/-! # Two hosts that are coupled until a bad state, along a whole run -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Common Setup
open SlotRuns (Engine)

theorem coupled_of_left {α β : Type} {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  refine mean_le p fun a ha => ?_
  rw [← mean_const p' (F a)]
  exact mean_mono p' fun b _ => hF a b (h a ha b)

theorem coupled_until {Q σ τ α : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
    {Rel : σ → τ → Prop} {Bad : σ → Prop}
    (steps : ∀ x s t, Rel s t → ¬ Bad s → Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (h x s) (h' x t))
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (p : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (lawWith h p s) (lawWith h' p t) := by
  have bad (p : Prog Q R α) (s : σ) (b : Bad s) (q : PMF (α × τ)) :
      Coupled (fun r r' => Bad r.2 ∨ (r.1 = r'.1 ∧ Rel r.2 r'.2)) 1 0 (lawWith h p s) q :=
    coupled_of_left q fun a ha _ => .inl (lawWith_inv stays p b a ha)
  induction p generalizing s t with
  | ret a => exact .pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    have := (Coupled.refl l).bind (f := fun a => lawWith h (k a) s) (f' := fun a => lawWith h' (k a) t)
      fun a b e => by subst e; exact ih a hs
    rwa [one_mul, add_zero] at this
  | ask x k ih =>
    by_cases b : Bad s
    · exact bad _ s b _
    · have := (steps x s t hs b).bind (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2)
        fun r r' e => e.elim (bad _ _ · _) fun e => e.1 ▸ ih r.1 e.2
      rwa [one_mul, add_zero] at this

theorem steps_of (h₁ : StepStart) (h₂ : StepBatch) (h₃ : StepItem) (h₄ : StepRun) : Steps := by
  intro Γ G J h H E C cap a s hid k f c u v _
  rcases c with c | c
  · exact h₂ Γ G J h H E C cap a s hid k f _ u v trivial
  cases c <;> first
    | exact h₁ Γ G J h H E C cap a s hid k f _ u v trivial
    | exact h₂ Γ G J h H E C cap a s hid k f _ u v trivial
    | exact h₃ Γ G J h H E C cap a s hid k f _ u v trivial
    | exact h₄ Γ G J h H E C cap a s hid k f _ u v trivial

/-- Along a whole run, the two games stand side by side and give one result, or the state is bad. -/
def Runs : Prop := ForAll fun J h H E C cap a s hid => ∀ (α : Type) (B : (J a.2).Caller α),
  Coupled (fun r r' => Bad C cap r.2 ∨ (r.1 = r'.1 ∧ Rel H C s r.2 r'.2)) 1 0
    (lawWith (left J h H C a s hid) B (Left.start J h a)) (lawWith (right J h H E C cap a s hid) B (Right.start J h a))
theorem runs_of (h₁ : Steps) (h₂ : Stays) (h₃ : Starts) : Runs := fun Γ G J h H E C cap a s hid k f _ B =>
  coupled_until (fun c u v r b => (h₁ Γ G J h H E C cap a s hid k f c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (h₂ Γ G J h H E C cap a s hid k f) B
    (h₃ Γ G J h H E C cap a s hid k f)

variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat)
  (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The game over the world with marks, as a run under the host `left`. -/
theorem ran_plays {α : Type} (B : (J a.2).Caller α) : ran (J a.2) (h a.2) (plays H C a s (moved C hid) B) =
    (lawWith (left J h H C a s hid) B (Left.start J h a)).map fun r => ((r.1, r.2.1), r.2.2.2) :=
  ext_mean fun φ => by
    refine (mean_lawWith_map _ φ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_))
    rw [mean_map]
    rfl
end ExactSeeds.SlotBatch.Joined.Proof
