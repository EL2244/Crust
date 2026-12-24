import Adaptive.Statement.Partition

namespace Adaptive

open Finset

theorem partition : PartitionClaim := by
  intro ι _ p p' ε hp hp'
  refine ⟨fun F h => ?_, fun h => ?_, fun R a hR ha h => ?_, fun hε h => ?_⟩
  · rw [mul_sum]; exact sum_le_sum fun π _ => h π
  · rw [← sum_add_distrib]; exact sum_le_sum fun π _ => h π
  · have ha0 : 0 < a := by linarith
    have h1 : 0 < a - 1 := by linarith
    have hq : a.HolderConjugate (a / (a - 1)) := Real.HolderConjugate.conjExponent ha
    have hx : ∀ π, 0 ≤ R * p' π := fun π => mul_nonneg hR (hp' π)
    have key := Real.inner_le_Lp_mul_Lq_of_nonneg (s := univ) (f := fun _ : ι => (1 : ℝ))
      (g := fun π => (R * p' π) ^ ((a - 1) / a)) hq (fun _ _ => zero_le_one)
      (fun π _ => Real.rpow_nonneg (hx π) _)
    have e : ∀ π, ((R * p' π) ^ ((a - 1) / a)) ^ (a / (a - 1)) = R * p' π := by
      intro π
      rw [← Real.rpow_mul (hx π), show (a - 1) / a * (a / (a - 1)) = 1 by field_simp, Real.rpow_one]
    simp only [one_mul, Real.one_rpow, sum_const, card_univ, nsmul_eq_mul, mul_one, e] at key
    rw [show 1 / (a / (a - 1)) = (a - 1) / a by field_simp, ← mul_sum] at key
    exact (sum_le_sum fun π _ => h π).trans key
  · have key := Real.Lp_add_le_of_nonneg (s := univ) (f := fun π => √(p' π)) (g := ε) (p := 2)
      (by norm_num) (fun π _ => Real.sqrt_nonneg _) (fun π _ => hε π)
    simp only [Real.rpow_two, Real.sq_sqrt (hp' _), ← Real.sqrt_eq_rpow] at key
    refine le_trans (Real.sqrt_le_sqrt (sum_le_sum fun π _ => ?_)) key
    calc p π = √(p π) ^ 2 := (Real.sq_sqrt (hp π)).symm
      _ ≤ (√(p' π) + ε π) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h π) 2

theorem lateTest : LateTestClaim := by
  intro Party Ω _ _ _ H k e bad pick hb hp
  let T := (range (k + 1)).biUnion fun j => powersetCard j H
  have hT : T.card ≤ ∑ j ∈ range (k + 1), H.card.choose j :=
    card_biUnion_le.trans (le_of_eq (sum_congr rfl fun j _ => card_powersetCard j H))
  calc (univ.filter fun ω => ω ∈ bad (H \ pick ω)).card
      ≤ (T.biUnion fun D => bad (H \ D)).card := by
        apply card_le_card
        intro ω hω
        refine mem_biUnion.mpr ⟨pick ω, ?_, (mem_filter.mp hω).2⟩
        exact mem_biUnion.mpr ⟨(pick ω).card, mem_range.mpr (Nat.lt_succ_of_le (hp ω).2),
          mem_powersetCard.mpr ⟨(hp ω).1, rfl⟩⟩
    _ ≤ ∑ D ∈ T, (bad (H \ D)).card := card_biUnion_le
    _ ≤ T.card * e := by
        simpa using sum_le_card_nsmul T (fun D => (bad (H \ D)).card) e fun D _ => hb _
    _ ≤ e * ∑ j ∈ range (k + 1), H.card.choose j := by
        rw [mul_comm]; exact Nat.mul_le_mul_left e hT

end Adaptive
