import Rime.Mldsa87.Witness.GameControlsStatement
/-! # Rime at ML-DSA-87: the premises of the control with T corrupt parties

At the 22 rows with witnesses, toy primitives meet the premises of Seized and of Ceremony. At those with N = T + 1,
one adversary with T corrupt parties, six moves and 2^12 calls wins surely. The pieces are 0 or have one coefficient
1. -/
open Rime.Mldsa87.MaskedForm.Model
namespace Rime.Mldsa87.MaskedForm.Witness.Controls
open Classical Finset Shared.Games Shared.GamesRime Common
def Premised : Prop := ∀ ρ ∈ liveRows, ∀ C, ∃ W : World ρ.n, W.C = C ∧ Works W ∧ Passes W ∧ (∀ j, j ≤ W.h) ∧
  (∃ D : PieceSet (setting ρ W), W.h ∈ D.1) ∧ Nonempty (Output ρ W)
def Varied : Prop := ∀ ρ ∈ rows[1] :: stockAll, ∀ C, ∃ W : World ρ.n, W.C = C ∧ Works W ∧ Passes W ∧ (∀ j, j ≤ W.h) ∧
  ∃ key key', ∀ lab lab', ρ.dist.draw (W.prf.use key (.piece lab)) ≠ ρ.dist.draw (W.prf.use key' (.piece lab'))
def Won : Prop := ∀ ρ ∈ liveRows, ρ.n = ρ.t + 1 → noTests.Ok ρ ∧ ∃ W : World ρ.n, W.C = univ.erase W.h ∧ #W.C = ρ.t ∧ Works W ∧
  Passes W ∧ (∀ j, j ≤ W.h) ∧ ∃ (D : PieceSet (setting ρ W)) (d : Output ρ W), W.h ∈ D.1 ∧
  (Sends Sum.isLeft (winner D d) 6 ∧ ∀ vk, Law.Calls Sum.isLeft (winner D d vk) (2 ^ 12)) ∧
  ∀ k : Counts, 1 ≤ k.qRun → 1 ≤ k.qG → 2 ^ 12 ≤ k.qH → ∀ e least weak, printed ⟨false, e⟩ _ k least weak (winner D d) = 1
def Rowed : Prop := Premised ∧ Varied ∧ Won
end Rime.Mldsa87.MaskedForm.Witness.Controls
