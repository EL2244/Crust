import NunatakCores.Wire.All.Statement
import Fips204.ReadsOn.Statement
/-! # Nunatak on cores where SampleInBall reads on

The bound holds for every game that runs as the model's up to a short answer of H (`Fips204/ReadsOn`). -/
noncomputable section
namespace NunatakCores.ReadsOn
open Finset Common _root_.ReadsOn Entries Wire Wire.All

/-- The step. The game makes at most four calls of H for a move, and four to verify. -/
def Step : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (e : Extra Γ) (C' : Finset Γ.Party) (Q K : ℕ) (A : AnyPlayer p R K) (h m : ℕ),
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Within alone (gameMany e C' Q A) (Pr (gameMany e C' Q A) + (h + 4 * m + 4 : ℕ) / 2 ^ 425)
/-- The bound of `Wire.All.Unforgeable`. -/
def Lead : Prop := ∀ (p : Profile) (Γ : Parties) (R : Rings Γ) (e : Extra Γ) (C' : Finset Γ.Party) (Q K : ℕ) [NeZero K]
    (A : AnyPlayer p R K) (h m : ℕ) (ε : ℝ), p.Ok → e.Ok → R.Ok ε → Γ.C ⊆ C' → #C' = Γ.f →
  Law.Calls Sum.isLeft A h → Law.Calls Sum.isRight A m →
  Within alone (gameMany e C' Q A)
    (K * (bound Q (simulate C' Q (All.hide e Q (All.anyKey e C' Q A))) (h + 16 * m) (2 * m) + 2 * m * ε) + (h + 4 * m + 4 : ℕ) / 2 ^ 425)
end NunatakCores.ReadsOn
