import ExactSeeds.SlotBatch.Proof.Joined.TopRun
import ExactSeeds.SlotBatch.Proof.Joined.TopReduces
import ExactSeeds.SlotBatch.Proof.Joined.TopClaims
/-! # The reduction, from the steps of the two games -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Common Setup
open SlotRuns (Engine)

/-- The reduction over the game with ideal batches, as a run under the host `right`. -/
theorem law_shared {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat)
    (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams) {α : Type} (B : (J a.2).Caller α) :
    (World.plain H E).env.law (shared G (rule J h) (.plain H E) C cap a s hid (through J h (.plain H E) a.2 B)) =
      (lawWith (right J h H E C cap a s hid) B (Right.start J h a)).map fun r => (r.1, r.2.2.1.2.signed, r.2.2.1.2.given) :=
  ext_mean fun φ => by
    refine (Env.mean_law _ _ φ).trans ((mean_pure _ _).trans ?_)
    refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans
      ((mean_lawWith_serve _ _ _ _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)))))
    rw [mean_map]
    rfl

theorem couples_of (hr : Runs) : Couples := by
  intro H E Γ G J h C cap k a s hid α B f g
  rw [ran_plays J h H C a s hid B, law_shared]
  refine Coupled.map ((hr Γ G J h H E C cap a s hid k ⟨f, g⟩ α B).mono (fun r r' e => ?_) le_rfl le_rfl)
  exact e.imp id fun e => ⟨e.1, e.2.signed, e.2.given⟩

theorem reduces_of (h₁ : ToWatched) (h₂ : ClashRare) (h₃ : GuessRare) (h₄ : NoMiss) (h₅ : PlayCounts) (h₆ : Relabel)
    (steps : Steps) (stays : Stays) (starts : Starts) : Reduces :=
  reduces_of_couples h₁ h₂ h₃ h₄ h₅ h₆ (couples_of (runs_of steps stays starts))
end ExactSeeds.SlotBatch.Joined.Proof
