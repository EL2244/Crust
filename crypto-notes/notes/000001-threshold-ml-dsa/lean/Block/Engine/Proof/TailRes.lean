import Block.Engine.Proof.Rules
import Moulin.Proof.Engine.TailRes
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin (Base.mean_add Base.mean_mono Base.mean_bind Base.mean_map Sampler.spread Sampler.weights)
export Moulin.Engine (Dist.aim Dist.wide Tail.Proxy Tail.Unit0 Tail.card_grid Tail.elems Tail.le_pow2 Tail.len2_co Tail.ph_proxy)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Tail
open Classical Finset Real
open scoped ENNReal
open _root_.Common (gauss)
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
variable {κ : Type} [Fintype κ]

theorem proxy_comp {X ι : Type} [Fintype ι] {P : PMF X} {φ : X → ι → ℝ} {v : ℝ} (h : Proxy P φ v) {e : κ → ι}
    (he : e.Injective) : Proxy P (fun x k => φ x (e k)) v := fun a => by
  have s (f : ι → ℝ → ℝ) (hf : ∀ i, f i 0 = 0) : ∑ k, f (e k) (a k) = ∑ i, f i (Function.extend e a 0 i) :=
    Fintype.sum_of_injective e he _ _ (fun i hi => by rw [Function.extend_apply' _ _ _ hi]; exact hf i)
      fun k => by rw [he.extend_apply]
  simp only [fun x => s (fun i y => y * φ x i) fun _ => zero_mul _, s (fun _ y => y ^ 2) fun _ => zero_pow two_ne_zero]
  exact h _
theorem ph_tail {sk : O} (h : Unit0 sk) : mean (Subgaussian.pi fun _ : Fin 656 × Fin 16384 => upto Q) (fun a =>
    mean (Subgaussian.pi fun _ : Fin 656 × Fin 16384 => gauss (Dist.wide 16 9062201101803).aim.1 0) fun z =>
      if Brief (fun k => elems z k - cen π0 (pos Q (elems a k * sk + elems z k))) then 0 else 1) ≤
    pow2 (-140) + pow2 (-140) := by
  have hw : Sampler.weights 16 9062201101803 = [1, 6, 41, 281, 1926, 13201, 90481, 620166,
      4250681, 29134601, 199691526, 1368706081, 9381251041, 64300051206,
      440719107401, 3020733700601, 9062201101803] := by decide +kernel
  have hs : (Dist.wide 16 9062201101803).aim.1 ^ 2 = 13.2 ^ 2 * 91446778649650969693940600 := by
    rw [Dist.aim, Sampler.spread, hw, mul_pow, sq_sqrt (by norm_num)]; norm_num
  have h0 : 0 < (Dist.wide 16 9062201101803).aim.1 := by rw [Dist.aim, Sampler.spread, hw]; norm_num
  have h2 : (2 : ℝ) ^ 118 * 1.0717 ≤ (2 ^ (59.05 : ℝ)) ^ 2 := by
    rw [← rpow_natCast _ 2, ← rpow_mul (by norm_num), show (59.05 : ℝ) * (2 : ℕ) = (118 : ℕ) + ((10 : ℕ) : ℝ)⁻¹ by norm_num,
      rpow_add (by norm_num), rpow_natCast]
    refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_) (by positivity)
    rw [rpow_inv_natCast_pow (by norm_num) (by norm_num)]; norm_num
  have p := ph_proxy (κ := Fin 656) h h0
  have t1 := p.len (by positivity) (y := 0.015) (T := (2 ^ 60) ^ 2) (by norm_num) (by rw [hs, card_grid]; norm_num)
  have t2 := (proxy_comp p (e := fun j : Fin 176 × Fin 16384 => (j.1.castLE (by norm_num), j.2))
    ((Fin.castLE_injective (by norm_num : 176 ≤ 656)).prodMap Function.injective_id)).len (by positivity) (y := 0.015)
    (T := (2 ^ (59.05 : ℝ)) ^ 2) (by norm_num) (by rw [hs, card_grid]; refine le_trans ?_ h2; norm_num)
  rw [card_grid] at t1 t2
  refine le_trans ?_ (add_le_add (t1.trans (le_pow2 (by norm_num))) (t2.trans (le_pow2 (by norm_num))))
  rw [← Base.mean_add]
  simp only [Base.mean_bind, Base.mean_map]
  refine Base.mean_mono _ fun a _ => Base.mean_mono _ fun z _ => ?_
  simp only [Brief, len2_co, Int.cast_sum, Int.cast_pow]
  split_ifs with a b c <;> simp_all
end MoulinBlock.Engine.Tail
