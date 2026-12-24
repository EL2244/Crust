import Gyre.Band.Main
/-! # The matrix term of band opening as a Fourier sum

Each bound with wide masks pays the mean of `min 1 (N (irregular + 7/4 fine))`. The term `irregular` is the distance of this circuit's own openings from uniform
values, so those bounds keep their form under any cap on the band, and their content lies in the size of the term. Here it is bounded by `eta`,
a sum over frequencies that reads the matrix alone. The premise on a fixed ExpandA can therefore be read at `eta`, as in proofs/band-opening.md. -/
noncomputable section
namespace Gyre.Band
open Common Common.Regularity Common.Regularity.Windows Finset
open scoped BigOperators

/-- One envelope `G` serves all matrices. The sum has mean at most `2^-200` over a uniform matrix, and it may stand for `irregular` in each bound. -/
def Fourier : Prop := ∃ G : Fq → ℝ, 𝔼 A, eta G A ≤ 1 / 2 ^ 200 ∧ (∀ A, irregular A ≤ eta G A) ∧
  ∀ (E : Rho → Mat) (N : ℕ), 𝔼 rho, min 1 (N * (irregular (E rho) + 7 / 4 * fine (E rho))) ≤
    𝔼 rho, min 1 (N * (eta G (E rho) + 7 / 4 * fine (E rho)))
theorem fourier : Fourier :=
  let ⟨G, hG, le⟩ := near
  ⟨G, (meanEta G hG).2, le, fun _ N => expect_le_expect fun _ _ =>
    min_le_min le_rfl (mul_le_mul_of_nonneg_left (add_le_add (le _) le_rfl) (Nat.cast_nonneg N))⟩
end Gyre.Band
