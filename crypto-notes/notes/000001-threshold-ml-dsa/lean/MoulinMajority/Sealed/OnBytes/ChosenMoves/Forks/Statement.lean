import MoulinMajority.Sealed.OnBytes.ChosenMoves.Statement
/-! # The sealed game on bytes with chosen keys and resharing: corrupt and forked parties, counted together

The bounds of `ChosenMoves/Statement` ask that each session of all keys keeps a good party. With f fixed at (T - 1)/2, and at most e honest parties whose steps fork among the signers of a batch,
the parties of a key generation or the old parties of a resharing, f + e below the threshold meets this budget. The count ranges over all sessions of all keys,
and a copy that only drops is a fork once it and another process have taken that step under one identifier. -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
open Common Common.Threshold

/-- A forgery of either kind or a right secret with at most e forked parties in each session lies within the budget. -/
def Borne : Prop := ∀ (G : Setup) (K : MoulinMajority.Kem) (e : ℕ → ℕ), G.Ok → (∀ ρ, (G.members ρ).Nonempty → G.f ρ + e ρ < G.threshold ρ) →
  (∀ A, reach K (fun (f : Claim) g => do
    pure ((← (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ Excused g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤
      reach (G := G) K forged A) ∧
  (∀ A, reach K (fun (f : Claim) g => do
    pure ((← (layered (wire K G)).verify g.log.pub (f.1.rho, high f.1.t) f.2.1 f.2.2) ∧ Stored g.log f.1 ∧ ¬ ExcusedHere g.log f.1 f.2.1 ∧ Forked g.log e ∧ Capped g.log)) A ≤
      reach (G := G) K forgedHere A) ∧
  ∀ A, reach K (fun a g => do pure ((← found a g) ∧ Forked g.log e ∧ Capped g.log)) A ≤ reach (G := G) K (RealKem.exposed (wire K G)) A
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Making
