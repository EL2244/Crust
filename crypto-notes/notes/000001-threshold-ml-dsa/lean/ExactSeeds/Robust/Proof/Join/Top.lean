import ExactSeeds.Robust.Proof.Join.RelRules
import ExactSeeds.Robust.Proof.Join.TopRun
import ExactSeeds.Robust.Proof.Join.TopReduces
import ExactSeeds.Robust.Proof.Join.TopClaims
/-! # The reduction and the claims, from the steps -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Common Setup

namespace Top
/-- The reduction over the game with ideal batches, as a run under the host `right`. -/
theorem law_shared {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (h : ∀ A, (J A).D.Sound) (H : Bytes → Out) (E : Rho → Mat)
    (cap : ℕ) (a : Rho × Mat) (s : Pair) (hid : G.Streams) {α : Type} (B : (J a.2).Caller α) :
    (World.plain H E).env.law (shared G (rule J h) (.plain H E) cap a s hid (through J h (.plain H E) (a, image a.2 s) B)) =
      (lawWith (right J h H E cap a s hid) B (Right.start J h a)).map fun r =>
        (r.1, r.2.2.1.2.1.signed, r.2.2.1.2.1.given, r.2.2.1.2.1.values) :=
  ext_mean fun φ => by
    refine (Env.mean_law _ _ φ).trans ((mean_pure _ _).trans ?_)
    refine (mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans
      ((mean_lawWith_serve _ _ _ _ _ _).trans ((mean_lawWith_map _ _ _ _ _).trans ((mean_lawWith_serve _ _ _ _ _ _).trans ?_)))))
    rw [mean_map]
    rfl

theorem couples_of (hr : Runs) : Couples := by
  intro H E Γ G J h cap a s hid α B f g
  rw [ran_plays J h H a s hid B, law_shared]
  refine Coupled.map ((hr Γ G J h H E cap a s hid f g α B).mono (fun r r' e => ?_) le_rfl le_rfl)
  exact e.imp id fun e => ⟨e.1, e.2.signed, e.2.given⟩
/-- A state with no mark stands beside a state of the ideal game whose cap is its own count of attempts. -/
theorem single_of (hr : Runs) (once : Once) : Single := by
  intro H Γ G J h a s hid α B f g r hm no
  rw [ran_plays J h H a s hid B, PMF.mem_support_map_iff] at hm
  obtain ⟨u, hu, rfl⟩ := hm
  obtain ⟨v, (x | x | x) | x⟩ := partner (hr Γ G J h H 0 u.2.1.st.attempts a s hid f g α B) hu
  exacts [absurd (.inl x) no, absurd (.inr x) no, absurd x (lt_irrefl _), once Γ G J h H 0 0 a s hid f g _ _ x.2]
end Top

theorem steps_of (h₁ : StepStart) (h₂ : StepBatch) (h₃ : StepItem) (h₄ : StepRun) (h₅ : StepAccount) : Steps := Top.steps h₁ h₂ h₃ h₄ h₅
theorem reduces_of (h₀ : HopAccounts) (h₁ : ToWatched) (h₂ : ClashRare) (h₃ : GuessRare) (h₄ : NoMiss) (h₅ : PlayCounts) (h₆ : Relabel)
    (steps : Steps) (stays : Stays) (starts : Starts) (once : Once) : Reduces :=
  Top.reduces_of_couples h₁ h₂ h₃ h₄ h₅ h₆ (Top.couples_of (Top.runs_of steps stays starts)) h₀
    (Top.single_of (Top.runs_of steps stays starts) once)
theorem quietReduces_of (h₁ : ToWatched) (h₂ : ClashRare) (h₃ : GuessRare) (h₄ : NoMiss) (h₅ : PlayCounts) (h₆ : Relabel)
    (steps : Steps) (stays : Stays) (starts : Starts) : QuietReduces :=
  Top.quietReduces_of_couples h₁ h₂ h₃ h₄ h₅ h₆ (Top.couples_of (Top.runs_of steps stays starts))
end ExactSeeds.Robust.Join.Proof
