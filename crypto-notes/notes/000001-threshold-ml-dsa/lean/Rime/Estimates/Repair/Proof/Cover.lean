import Rime.Estimates.Repair.Model.Protocol
/-! # Suites 7 and 11: the sets whose seeds the proof hides -/
noncomputable section
namespace Rime.Estimates.Repair
open Classical Finset
variable {G : Setting}
/-- The family F holds C', each of its sets holds the corrupt parties, and each pair of honest parties, equal or not,
misses one of its sets. -/
def Covers (C' : PieceSet G) (F : Finset (PieceSet G)) : Prop :=
  C' ∈ F ∧ (∀ C ∈ F, G.W.C ⊆ C.1) ∧ ∀ i j, Honest i → Honest j → ∃ C ∈ F, i ∉ C.1 ∧ j ∉ C.1
/-- A least such family, taken by choice. It depends on public values alone. The step that hides seeds counts its size
times qRun names. -/
def cover (C' : PieceSet G) : Finset (PieceSet G) := epsilon fun F => Covers C' F ∧ ∀ F', Covers C' F' → #F ≤ #F'
/-- At T < N the family exists and has at most N (N + 1)/2 + 1 sets. Beside T - 1 corrupt parties it is C' alone. -/
def Covered : Prop := ∀ (G : Setting) (C' : PieceSet G), G.t < G.n → G.W.C ⊆ C'.1 → Covers C' (cover C') ∧
  (∀ F, Covers C' F → #(cover C') ≤ #F) ∧ #(cover C') ≤ G.n * (G.n + 1) / 2 + 1 ∧ (#G.W.C = G.t - 1 → cover C' = {C'})
end Rime.Estimates.Repair
