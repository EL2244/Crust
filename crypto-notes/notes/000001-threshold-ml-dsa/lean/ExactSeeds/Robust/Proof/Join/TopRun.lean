import ExactSeeds.Robust.Proof.Join.Rel
import ExactSeeds.SlotBatch.Proof.Joined.TopRun
/-! # The two games along a whole run -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof.Top
open Common Setup
open SlotBatch.Joined.Proof (coupled_until)

theorem steps (h₁ : StepStart) (h₂ : StepBatch) (h₃ : StepItem) (h₄ : StepRun) (h₅ : StepAccount) : Steps := by
  intro Γ G J h H E cap a s hid f g c u v _
  rcases c with c | c
  · exact h₂ Γ G J h H E cap a s hid f g _ u v trivial
  cases c <;> first
    | exact h₁ Γ G J h H E cap a s hid f g _ u v trivial
    | exact h₂ Γ G J h H E cap a s hid f g _ u v trivial
    | exact h₃ Γ G J h H E cap a s hid f g _ u v trivial
    | exact h₄ Γ G J h H E cap a s hid f g _ u v trivial
    | exact h₅ Γ G J h H E cap a s hid f g _ u v trivial

/-- Along a whole run, the two games stand side by side and give one result, or the state is bad. -/
def Runs : Prop := ForAll fun J h H E cap a s hid => ∀ (α : Type) (B : (J a.2).Caller α),
  Coupled (fun r r' => Bad cap r.2 ∨ (r.1 = r'.1 ∧ Rel H s r.2 r'.2)) 1 0
    (lawWith (left J h H a s hid) B (Left.start J h a)) (lawWith (right J h H E cap a s hid) B (Right.start J h a))
theorem runs_of (h₁ : Steps) (h₂ : Stays) (h₃ : Starts) : Runs := fun Γ G J h H E cap a s hid f g _ B =>
  coupled_until (fun c u v r b => (h₁ Γ G J h H E cap a s hid f g c u v trivial r b).mono
    (fun _ _ e => e.imp id fun e => ⟨e.1.symm, e.2⟩) le_rfl le_rfl) (h₂ Γ G J h H E cap a s hid f g) B
    (h₃ Γ G J h H E cap a s hid f g)

variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat)
  (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
/-- The game over the world with marks, as a run under the host `left`. -/
theorem ran_plays {α : Type} (B : (J a.2).Caller α) : ran (J a.2) (h a.2) (plays H a s (moved hid) B) =
    (lawWith (left J h H a s hid) B (Left.start J h a)).map fun r => ((r.1, r.2.1.st), r.2.2.2) :=
  ext_mean fun φ => by
    refine (mean_lawWith_map _ φ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans
      ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)))
    rw [mean_map]
    rfl
end ExactSeeds.Robust.Join.Proof.Top
