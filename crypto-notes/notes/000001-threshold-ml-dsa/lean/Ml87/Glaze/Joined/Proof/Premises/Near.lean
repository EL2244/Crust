import Ml87.Glaze.Centred.Game.Proof.Near
import Ml87.Glaze.Joined.Proof.Premises.Tilt
import Ml87.Glaze.Joined.Proof.Session.Parts
-- A copy of `Glaze.Joined.Proof.Premises.Near` at the constants of ML-DSA-87.
/-! # A sampler that leaves a small remainder lies near one that covers the weights -/
noncomputable section
namespace Glaze.Game.Joined.Prem
open Common hiding Vec
open Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {ι β : Type} [Fintype ι] {R : Rotation} {K : ℕ} {L : Line} {Z s : ℝ}

theorem excess_mixture (hZ : 1 ≤ Z) (p q q' : PMF β) :
    Common.excess (PMF.bernoulli (min (1 / Z).toNNReal 1) (min_le_right ..) >>= fun b => if b then p else q)
      (PMF.bernoulli (min (1 / Z).toNNReal 1) (min_le_right ..) >>= fun b => if b then p else q') ≤ .ofReal (Z - 1) * Common.excess q q' := by
  refine (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 hZ)).trans ?_
  rw [Common.excess, Common.excess, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, ENNReal.mul_sub fun _ _ => ENNReal.ofReal_ne_top, Game.Prem.mixture_apply hZ, Game.Prem.mixture_apply hZ]
  exact add_tsub_add_le_tsub_left
theorem near_block (hZ : 1 ≤ Z) (hs : 0 ≤ s) (hK : 0 < K) (h : ℕ) {p p' : ℕ → Chal → PMF ((ι → Twist R) × ℤ)}
    (near : ∀ k c, .ofReal (Z - 1) * Common.excess (p k c) (p' k c) ≤ .ofReal s) (picks : Fin K → Option Chal) :
    statDist (tilted L Z h K p picks) (tilted L Z h K p' picks) ≤ K * s := by
  rw [statDist_le_iff (by positivity), tilted_eq _ _ hK, tilted_eq _ _ hK]
  refine (excess_bind_right ..).trans (mean_le _ fun ω _ => (excess_bind_right ..).trans (mean_le _ fun v _ =>
    (excess_mixture (one_le_block hZ K) ..).trans ?_))
  rw [add_sub_cancel_left, ENNReal.ofReal_mul K.cast_nonneg, ENNReal.ofReal_mul K.cast_nonneg, mul_assoc]
  refine mul_le_mul_right ((mul_le_mul_right (excess_bind_right ..) _).trans ?_) _
  rw [← mean_mul]
  refine mean_le _ fun k _ => ?_
  unfold branch
  cases picks k
  · simp
  · exact (mul_le_mul_right (excess_map ..) _).trans (near ..)
theorem nearby : Nearby := by
  intro Γ n U fit
  have one (r C e c h) : ∃ p : PMF ((Party Γ.ρ → Twist Γ.R) × ℤ), ((Γ.line r).Crew C h → Fit c → ∀ x, weight (Γ.line r) C e c h x ≤ .ofReal (n.Z - 1) * p x) ∧
      .ofReal (n.Z - 1) * Common.excess p (Γ.heavy r C e c h) ≤ .ofReal n.spill := by
    by_cases y : (Γ.line r).Crew C h ∧ Fit c
    · obtain ⟨spill, l, small⟩ := (fit.covers r).2 C h e c y.1 y.2
      obtain ⟨p, cover, near⟩ := Near.exists_cover ENNReal.ofReal_ne_top _ l ((fit.chances r).1.lack C h e c y.1 y.2)
      exact ⟨p, fun _ _ => cover, near.trans small⟩
    · exact ⟨_, fun a b => (y ⟨a, b⟩).elim, by rw [excess_self, mul_zero]; exact zero_le⟩
  choose heavy cover near using one
  refine ⟨heavy, fun r => ⟨le_rfl, fun C h e c a b => ⟨0, fun x => (cover r C e c h a b x).trans le_self_add, by simp⟩⟩, fun A e c => ?_⟩
  exact near_block (fit.chances 0).1.ranges.1 (fit.covers 0).1 ((by norm_num : 0 < 2).trans_le (lines_sizes _ (fit.lines.2 _)).2.2.2.2.2.1) _ (fun _ _ => near ..) c

end Glaze.Game.Joined.Prem
