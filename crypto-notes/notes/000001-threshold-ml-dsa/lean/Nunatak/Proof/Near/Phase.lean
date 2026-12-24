import Nunatak.Proof.Near.Hop
import Nunatak.Proof.Near.Far
import Nunatak.Proof.StrongPlan
/-! # The near phase

On the detached game in its strong form, a forgery near an attempt that is never opened costs, for each attempt, one term
of decision MLWE at the masks' distribution and `count`: the union bound over attempts (`strong_le_far`), and for each
attempt the comparison with `nearTest` on a true sample and the count on a uniform one (`nearMass_toReal_le`). -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open scoped BigOperators ENNReal

theorem nearPhase : NearPhase := by
  intro H expandA N B hN
  dsimp only
  refine (strong_le_far H expandA N B hN).trans ?_
  have h : ∑ τ ∈ range N, (nearMass H expandA N B τ).toReal ≤
      ∑ τ ∈ range N, ((World.plain H expandA).mlwe maskKey (nearTest (.plain H expandA) N B τ) + count) :=
    Finset.sum_le_sum fun τ _ => nearMass_toReal_le H expandA N B τ
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  linarith
end Nunatak
