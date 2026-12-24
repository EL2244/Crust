import Rime.Proof.Lemmas.Hints.Meas
import Rime.Proof.Lemmas.Sampler.Stmt
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Avg
-- A copy of `Rime.Proof.Lemmas.Sampler.Hop`, cut to what is used here, with no constant changed.
open MeasureTheory
open scoped ENNReal NNReal BigOperators

set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Sampler.Hop

section sampler
open Rime.Lemmas.Sampler

theorem map_unif_apply {Ω β : Type} [Fintype Ω] [Nonempty Ω] [DecidableEq β] (f : Ω → β) (b : β) :
    (PMF.uniformOfFintype Ω).map f b =
      ((Finset.univ.filter fun ω => f ω = b).card : ℝ≥0∞) / Fintype.card Ω := by
  classical
  rw [PMF.map_apply, tsum_fintype, div_eq_mul_inv, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_mul, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  simp only [PMF.uniformOfFintype_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem card_strings (N : ℕ) : Fintype.card (Fin 64 → Fin N → Bool) = 2 ^ (64 * N) := by
  simp [← pow_mul, mul_comm]

theorem PV_nonneg (B : Blk) (y : ℤ) : 0 ≤ PV B y := by unfold PV; positivity

end sampler

end Rime.Lemmas.Sampler.Hop
