import ExactSeeds.SlotBatch.Statement.Claims
/-! # Sizes on slots at the names that callers can count

This is `Joined.Statement.Joins` for batches and runs on slots. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Common
open SlotRuns (Engine)

/-- The counts with no names. -/
def Counts.unnamed (n : Counts) : Counts := { n with batch := { n.batch with names := 0 } }
/-- **Sizes at `2⁶⁸` names.** With the sizes and the other caps of `Size`, the sum stays under its figure. -/
def SizeAtJoins : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (l : ℕ) (n : Counts) (brief : Bool), J.E.Paired l →
  J.E.Rings l J.X.used → J.X.rowed ⊆ J.X.used → G.Sized → n.unnamed.Capped J brief → n.batch.names ≤ 2 ^ 68 →
  J.term n (Engine.least brief) + G.bound n.runs (Engine.least brief) < machinery brief
end ExactSeeds.SlotBatch.Joined
