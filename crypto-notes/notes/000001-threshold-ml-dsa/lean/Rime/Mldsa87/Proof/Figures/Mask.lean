import Rime.Mldsa87.Proof.Figures.Defs
import Rime.Mldsa87.Proof.Figures.MaskCount
import Rime.Proof.Bound.Mask
open Common Rime.Lemmas.Sampler
noncomputable section
namespace Rime.Mldsa87.Constants
open Classical Finset Function Shared.Games Shared.GamesRime Real
open Rime.Lemmas.Sampler (qM maskVal maskC leInt Fof maskS)
open Rime.Constants (map_eq_count card_blocks maskLaw_nonneg maskS_nonneg moment_one' moment_of_prod)
open scoped ENNReal

theorem maskOf_val (X : Fin 138 → Block) (p : Fin (7 * 256)) : (maskOf X p).val = maskVal (Fof X) 10 p := by
  have hp : p.val / 13 < 138 := by omega
  simp only [maskOf, maskVal, ZMod.val_natCast, leInt, le, B.slice, Fof, show maskC 10 = 13 from rfl, dif_pos hp]
  rw [sum_range]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [dif_pos (by omega), dif_pos (by omega)]

theorem mask_count (n : ℕ) (h : Samp.maskCalls 10 = n) (x : ℕ → ℕ) {_ : Fintype (Fin n → Block)}
    {_ : DecidablePred fun X : Fin n → Block => ∀ p ∈ range 1792, maskVal (Fof X) 10 p = x p} :
    (#(univ.filter fun X : Fin n → Block => ∀ p ∈ range 1792, maskVal (Fof X) 10 p = x p) : ℝ) / 256 ^ (n * 136) =
      ∏ p ∈ range 1792, Lemmas.Sampler.maskLaw qM 80 (x p) := by
  subst h
  convert Samp.mask_law 10 (by norm_num) (by norm_num) x

theorem mask_apply (v : Vec 7 Fq) : maskLaw v = ∏ p, ENNReal.ofReal (Lemmas.Sampler.maskLaw qM 80 (v p).val) := by
  let x (p : ℕ) : ℕ := if h : p < 1792 then (v ⟨p, h⟩).val else 0
  have hx : ∀ p : Fin (7 * 256), x p = (v p).val := fun p => dif_pos p.2
  rw [maskLaw, map_eq_count maskOf v (fun X => ∀ p ∈ range 1792, maskVal (Fof X) 10 p = x p) fun X => ?_, card_blocks,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ => maskLaw_nonneg _ _ _]
  · refine congrArg _ ((mask_count 138 rfl x).trans ?_)
    rw [prod_range]
    exact prod_congr rfl fun p _ => congrArg _ (hx p)
  · refine ⟨fun e p hp => ?_, fun e => funext fun p => ZMod.val_injective _ ?_⟩
    · rw [hx ⟨p, mem_range.1 hp⟩, ← e]; exact (maskOf_val X ⟨p, mem_range.1 hp⟩).symm
    · rw [maskOf_val, e p (mem_range.2 p.2), hx]

theorem mask_moment_eq {a : ℝ} (ha : 0 ≤ a) : moment a maskLaw (unif _) = .ofReal (maskS qM 80 a ^ 1792) := by
  rw [moment_of_prod ha _ (fun r : Fq => .ofReal (Lemmas.Sampler.maskLaw qM 80 r.val)) mask_apply, ZMod.card,
    moment_one' q rfl 80 a ha, ENNReal.ofReal_pow (maskS_nonneg _ _ _)]

theorem mask_moment {b : ℕ} (h : 2 ≤ b) (h' : b ≤ 2 ^ 40) :
    moment b maskLaw (unif _) ≤ .ofReal (exp (1792 * b ^ 2 / 2 ^ 116)) := by
  rw [mask_moment_eq (Nat.cast_nonneg b)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (maskS_nonneg _ _ _) (Bound.maskS_le h h') _).trans (le_of_eq ?_))
  rw [← exp_nat_mul]; congr 1; push_cast; ring
end Rime.Mldsa87.Constants
