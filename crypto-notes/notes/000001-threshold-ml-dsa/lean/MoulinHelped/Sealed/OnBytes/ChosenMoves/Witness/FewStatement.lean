import MoulinHelped.Sealed.OnBytes.ChosenMoves.Statement
/-! # Helped Moulin: moves from few honest old parties are in the game

No run has such a move. These claims read the task and the test of bytes alone. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Classical Finset Common Common.Threshold

/-- In each fit move a dealing has at least one output and at most as many as there are honest old parties, the deal has the new degree, and each old party takes a seeded point from an honest new party. -/
def Deals : Prop := ∀ (G : Setup) (S : Finset (Party G)) (key : KeyInfo) (ρ : ℕ), G.Ok → let t : Task G := .reshare S key ρ; t.Ok →
  (1 ≤ t.width ∧ t.width ≤ #(S \ G.corrupt) ∧ t.degree true = G.f ρ) ∧ ∀ i ∈ S, ∃ j ∈ t.seeded true i, j ∈ G.members ρ ∧ j ∉ G.corrupt
/-- Within the premises on counts, a move from 64 of 128 parties, 63 of them corrupt, is fit, has one output for each dealing, and each party takes its bytes. -/
def FromFew : Prop := ∃ (G : Setup) (K : MoulinHelped.Kem) (x : Party G → Dig) (y : ℕ → Bytes) (S : Finset (Party G)), Fits G (4 * (2 ^ 128 + 2 ^ 32 + 2 ^ 64) + 5 * 2 ^ 54) (2 ^ 54 + G.n) ∧
  S ⊆ G.members 0 ∧ #(G.members 0) = 128 ∧ #S = 64 ∧ #(S \ G.corrupt) = 1 ∧ ∀ key : KeyInfo, key.committee = 0 → let t := Task.reshare (G := G) S key 1
    t.Ok ∧ t.width = 1 ∧ ∀ i, Takes (RealKem.publicKeys K x) K i t (y 0, y 1)
end MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
