import Moulin.Live.Proof.Figure
import Moulin.Live.Proof.Join
import Moulin.Live.Gap
import Moulin.Correct.Main
/-! # The second part of the sampler's dithers, and the response from lifted shares -/
noncomputable section
namespace Moulin.Live
open Common Finset Real
open scoped ENNReal

theorem sampledProxySecond : SampledProxySecond := fun n d k l => by
  unfold summedSecond
  rw [mean_map', mul_pow, Real.sq_sqrt (by positivity)]
  have e (v : Fin n → Vec 6 ℤ) : ENNReal.ofReal (exp (l * ((∑ i, v i) k : ℤ))) = ∏ i, .ofReal (exp (l * v i k)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, Finset.sum_apply, Int.cast_sum, mul_sum]
  simp only [e]
  rw [Gauss.mean_each_prod _ fun (_ : Fin n) (x : Vec 6 ℤ) => .ofReal (exp (l * x k))]
  refine (Finset.prod_le_prod' fun i _ => (Gauss.mean_each_coord (fun _ => Sampler.wide d) k
    (fun z => .ofReal (exp (l * z)))).trans_le (proxy_wide d l)).trans_eq ?_
  rw [prod_const, card_univ, Fintype.card_fin, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
  congr 2; ring
theorem lifted : Lifted := fun n j X X₀ o cs hn hX ho hc => by
  refine le_trans ?_ ((figureSummed n j).2 hn)
  unfold longChanceWith drawnWith summed
  simp only [mean_bind', mean_pure', mean_map']
  refine mean_mono _ fun β _ => mean_mono _ fun e _ => ind_mono fun h => ?_
  by_contra hno
  push_neg at hno
  obtain ⟨y, hy, near⟩ := honest_nonce 5 Size.small.lift₁ (by norm_num [Moulin.P, q, Size.lift₁]) 5 (Fin n) (X β) (X₀ β) e (β.nonce j).1 (hX β)
  apply h
  rw [hy]
  have m : modq (y + o β e + cs β e) = modq y + modq (o β e) + modq (cs β e) := by funext k; simp [modq]
  rw [← m]
  refine join 5 n (β.nonce j).1 y (∑ i, e i) _ _ (by norm_num) (fun k => ?_) (ho β e) (hc β e) hno
  have := near k
  rwa [Fintype.card_fin, ← Int.cast_sum, ← Finset.sum_apply] at this
end Moulin.Live
