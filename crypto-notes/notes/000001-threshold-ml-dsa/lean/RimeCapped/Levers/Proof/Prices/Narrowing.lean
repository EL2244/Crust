import RimeCapped.Proof.Prices.Narrowing
import RimeCapped.Levers.Proof.Prices.Cosets
/-! # A density that is narrowed in one direction -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Real Matrix Common Smoothing MeasureTheory ProbabilityTheory
variable {ρ : Row}
theorem inner_eq (I : ρ.Places) (u v : Centre) : Row.inner I u v = ∑ i, join u i * join v i / join (lowered 0 I) i := by
  rw [Fintype.sum_sum_type, Row.inner, ← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp]
  simp only [join_inl, join_inr, lowered, sub_zero, zero_mul]

theorem narrowing : Narrowing := by
  intro ρ κ F A G I v u w hv
  obtain ⟨⟨h0, h1, -⟩, ⟨e0, -⟩, ⟨z0, z1⟩, g00, -⟩ := F.smoothing
  have P := (F.above_zero I).positive F
  have hε : epsM (barA A) (fun i => dualVar (κ.ζ * join (lowered 0 I) i)) ≤ κ.ε := by
    convert G I using 2
    funext i
    rcases i with i | i <;> simp [join_inl, join_inr, lowered]
  have key := Shifted.narrowed_le (barA A) P.joined h0 h1 z0 z1 g00 hε (d := join v) (inner_eq I v v ▸ hv) (join u)
    fun c => w (finProdFinEquiv c)
  have r0 : 0 < √κ.ζ' := sqrt_pos.2 z0
  have k0 : 0 ≤ 1 / κ.ζ' - 1 := sub_nonneg.2 (one_le_one_div z0 z1.le)
  have nn (y : Pair) : 0 ≤ narrowed I κ.ζ' v (cast y - u) := by
    rw [narrowed, density_eq_bell]
    exact mul_nonneg (div_nonneg (bell_nonneg _ _) r0.le) (exp_pos _).le
  have le (y : Pair) : narrowed I κ.ζ' v (cast y - u) ≤ bell (lowered 0 I) (cast y - u) / √κ.ζ' := by
    rw [narrowed, density_eq_bell]
    refine mul_le_of_le_one_right (div_nonneg (bell_nonneg _ _) r0.le) (exp_le_one_iff.2 ?_)
    rw [neg_mul, neg_div, neg_nonpos]
    exact div_nonneg (mul_nonneg k0 (sq_nonneg _)) zero_le_two
  have c0 (y : Pair) : 0 ≤ if image A y = w then narrowed I κ.ζ' v (cast y - u) else 0 := by split_ifs; exacts [nn y, le_rfl]
  have s : Summable fun y : Pair => if image A y = w then narrowed I κ.ζ' v (cast y - u) else 0 :=
    ((P.summable u).div_const _).of_nonneg_of_le c0 fun y => by split_ifs; exacts [le y, (nn y).trans (le y)]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal (?_ : ∑' y : Pair,
    (if image A y = w then narrowed I κ.ζ' v (cast y - u) else 0) ≤ _))
  · rw [ENNReal.ofReal_tsum_of_nonneg c0 s]
    exact tsum_congr fun y => by split_ifs <;> simp
  rw [card_rows, ← (join (S := ℤ)).tsum_eq] at key
  rw [le_div_iff₀ qpow_pos, mul_comm, Choice.narrow, one_add_div r0.ne', le_div_iff₀ r0, mul_assoc, ← tsum_mul_right]
  refine le_trans (le_of_eq (congrArg _ (tsum_congr fun y => ?_))) key
  by_cases c : image A y = w
  · rw [if_pos c, if_pos ((image_iff A y w).1 c), narrowed, density_eq_bell, bell_eq, inner_eq, mul_right_comm,
      div_mul_cancel₀ _ r0.ne']
    refine congrArg (fun s => _ * exp (-(1 / κ.ζ' - 1) * s ^ 2 / 2)) (sum_congr rfl fun i _ => ?_)
    rcases i with i | i <;> rfl
  · rw [if_neg c, if_neg fun g => c ((image_iff A y w).2 g), zero_mul]
end RimeCapped.Levers
