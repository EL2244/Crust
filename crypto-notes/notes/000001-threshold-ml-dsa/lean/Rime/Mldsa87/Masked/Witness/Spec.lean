import Rime.Mldsa87.Masked.Statement
/-! # The masked form at ML-DSA-87: witnesses for the bound in the inner game

The worlds have toy primitives, and the wins come by luck on the oracles. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Bound
open Classical Finset Shared.Games Common
/-- The rate at which a piece is kept is above 0 at each row, so no bound divides by 0. -/
def Passes : Prop := ∀ ρ ∈ allowed, ∀ W, 0 < Core.passRate (Masked.setting ρ W)
/-- For each of the weak, released and strong wins, an adversary meets the hypotheses of Counted and Quantum and wins with
a chance above 0. The claim asks for no honest step. -/
def MetBy {G : Setting} (T : Signer G) : Prop := 1 ≤ G.W.qG ∧ 1 ≤ G.W.qS ∧ ∃ (C' : PieceSet G) (ld : Party G), Fit C' ld ∧ ∀ c,
  ∃ (A : Foe T) (h N : ℕ), A.Caps Call.isOra 1 1 1 h ∧ (∀ i, Law.Calls Call.isOra (A.shadow i) (h + 1)) ∧
    Sends Call.isOra A.shadow N ∧ 0 < (game T c).chance A.shadow
/-- The sizes (T, N, number of corrupt parties) of the witnesses. -/
def sizes : List (ℕ × ℕ × ℕ) := [(2, 3, 1), (2, 2, 1), (2, 2, 0)]
/-- The hypotheses are met at once at some row of each size. The proof takes rows with Gaussian pieces. -/
def Met : Prop := (∃ x : Choice, x.Ok) ∧ ∀ z ∈ sizes,
  ∃ ρ ∈ rows, ρ.t = z.1 ∧ ρ.n = z.2.1 ∧ ∃ W : World ρ.n, #W.C = z.2.2 ∧ MetBy (Masked.signer ρ W)
end Rime.Mldsa87.MaskedForm.Bound
