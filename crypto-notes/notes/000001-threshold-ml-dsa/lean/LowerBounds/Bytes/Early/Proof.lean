import LowerBounds.Bytes.Early.Statement
import LowerBounds.Bytes.Spectral.Proof.Numbers
/-! # The bound on an early view, and its rows -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 100000
noncomputable section
namespace LowerBounds.Bytes.Early
open Common Classical Finset Spectral
open scoped ENNReal

theorem bound : Bound := fun V M G _ _ J X χ sim a ξ₁ ξ₂ Ω ν J0 Jt t1 t2 hc hΩ h1 h2 hp hν => by
  let A : V → ℝ≥0∞ := fun v => mean χ fun u => ∑ z ∈ X.outs v, min (X.shown v u z) (min (sim v z) J)
  let g : V → ℝ≥0∞ := fun v => ∑ z ∈ X.outs v, min (sim v z) J
  let C : ℝ≥0∞ := (Ω * returns χ ν) ^ (ν : ℝ)⁻¹
  have hC : C ^ ν = Ω * returns χ ν := ENNReal.rpow_inv_natCast_pow (by omega) _
  have sJ : ∀ v u z, X.shown v u z ≤ J := fun v u z =>
    (X.shown_le v u z).trans (mul_le_of_le_one_right' (PMF.coe_le_one _ _))
  have JJ : J * J⁻¹ = 1 := ENNReal.mul_inv_cancel J0 Jt
  have one : ∀ v, A v ^ 2 ≤ J * C * g v := fun v => by
    have h := core M G χ (X.act v) (X.nonce v) (fun u z => J⁻¹ * X.shown v u z) (fun z => J⁻¹ * min (sim v z) J) (X.outs v) ν
      (hc v) (fun u z => (mul_le_mul_right (X.shown_le v u z) _).trans_eq (by rw [← mul_assoc, mul_comm J⁻¹, JJ, one_mul]))
      (fun z => ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 J0) (ne_top_of_le_ne_top Jt (min_le_right _ _))) hν
    have m : ∀ x y : ℝ≥0∞, min (J⁻¹ * x) (J⁻¹ * y) = J⁻¹ * min x y := fun x y =>
      (Monotone.map_min (f := (J⁻¹ * ·)) fun _ _ e => mul_le_mul_right e _).symm
    simp only [m, ← mul_sum, mean_mul] at h
    have h' : (J⁻¹ * A v) ^ 2 ≤ C * (J⁻¹ * g v) := by
      refine (ENNReal.pow_le_pow_left_iff (n := ν) (by omega)).1 ?_
      rw [← pow_mul, mul_pow C, hC]
      exact h.trans (by gcongr; exact hΩ v)
    calc A v ^ 2 = (J * J⁻¹) ^ 2 * A v ^ 2 := by rw [JJ, one_pow, one_mul]
      _ = J ^ 2 * (J⁻¹ * A v) ^ 2 := by ring
      _ ≤ J ^ 2 * (C * (J⁻¹ * g v)) := mul_le_mul_right h' _
      _ = (J * J⁻¹) * (J * C * g v) := by ring
      _ = _ := by rw [JJ, one_mul]
  have err : ∀ (f : V → M → ℝ≥0∞) (d : V → M → G → ℝ≥0∞) (ξ : ℝ≥0∞),
      (mean X.view fun v => mean χ fun u => ∑' z, d v u z) ≤ ξ →
      (∀ v u, f v u ≤ ∑ z ∈ X.outs v, (min (X.shown v u z) (min (sim v z) J) + d v u z)) →
      (mean X.view fun v => mean χ (f v)) ≤ mean X.view A + ξ := fun f d ξ hξ hf => by
    refine le_trans ?_ (add_le_add_right hξ _)
    simp only [A, ← mean_add]
    refine mean_mono _ fun v _ => mean_mono _ fun u _ => (hf v u).trans ?_
    rw [sum_add_distrib]; exact add_le_add_right (ENNReal.sum_le_tsum _) _
  have k1 : X.rate χ ≤ mean X.view A + ξ₁ := err _ _ _ h1 fun v u => by
    rw [tsum_eq_sum (s := X.outs v) fun z hz => by_contra fun e => hz (X.lands v u z e)]
    refine sum_le_sum fun z _ => (X.passed_le v u z).trans ?_
    rw [min_comm (sim v z), ← min_assoc, min_eq_left (sJ v u z)]
    exact le_min_add _ (sim v z)
  have k2 : mean X.view g ≤ mean X.view A + ξ₂ := by
    refine le_trans (le_of_eq (mean_congr _ fun v _ => (mean_const χ _).symm)) (err _ _ _ h2 fun v u => sum_le_sum fun z _ => ?_)
    exact (le_min_add _ (X.shown v u z)).trans (add_le_add (min_comm _ _).le (tsub_le_tsub_right (min_le_left _ _) _))
  have fin : mean X.view A + ξ₂ ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top Ω) Jt)
    (mean_le _ fun v _ => mean_le _ fun u _ => (sum_le_card_nsmul _ _ J fun z _ => (min_le_left _ _).trans (sJ v u z)).trans
      (by rw [nsmul_eq_mul]; exact mul_le_mul_left (Nat.cast_le.2 (hΩ v)) _)), t2⟩
  have j : (1 * mean X.view A) ^ 2 ≤ J * C * (mean X.view A + ξ₂) := by
    have := cauchy X.view A fun _ => 1
    simp only [mul_one, one_pow, PMF.tsum_coe] at this
    rw [one_mul]
    exact this.trans ((mean_mono X.view fun v _ => one v).trans ((mean_mul ..).trans_le (mul_le_mul_right k2 _)))
  have := squeeze ((ENNReal.add_le_add_iff_right t1).1 (hp.trans k1)) fin j
  rw [one_mul] at this
  rw [pow_mul, ← hC, ← mul_pow, ← mul_pow]
  exact ENNReal.pow_le_pow_left this

theorem row {V : Type} (p x₁ x₂ j b ν k : ℕ) (X : Game V (Vec 5 ℤ) (Vec 5 ℤ) (j / 1000)) (sim : V → Vec 5 ℤ → ℝ≥0∞) (Ω : ℕ)
    (hc : ∀ v, ∃ c ≠ 0, ∀ u, X.act v u = scale c u) (hΩ : ∀ v, #(X.outs v) ≤ Ω) (hp : p / 10000 ≤ X.rate (boxInt 5 (-4) 8))
    (h1 : X.over (boxInt 5 (-4) 8) sim ≤ x₁ / 10000) (h2 : X.under (boxInt 5 (-4) 8) sim ≤ x₂ / 10000)
    (small : 0 < j ∧ x₁ < p ∧ 1 ≤ ν) (hk : 9 ^ ν * 9 ^ ν < 2 ^ k) (pos : 0 < count ν k)
    (num : 2 ^ b * (count ν k ^ (5 * 256) * (j * (p - x₁ + x₂) * 10000) ^ ν) ≤
      (p - x₁) ^ (2 * ν) * 1000 ^ ν * (9 ^ ν * 9 ^ ν) ^ (5 * 256)) : 2 ^ b ≤ Ω := by
  obtain ⟨j0, px, hν⟩ := small
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le' px.le
  rw [Nat.add_sub_cancel] at num
  have h := bound V _ _ _ X (boxInt 5 (-4) 8) sim (a / 10000) (x₁ / 10000) (x₂ / 10000) Ω ν
    (ENNReal.div_ne_zero.2 ⟨Nat.cast_ne_zero.2 j0.ne', by norm_num⟩) (by finiteness) (by finiteness) (by finiteness)
    (fun v => (injective_iff_map_eq_zero _).2 fun u e => by
      obtain ⟨c, hc, h⟩ := hc v; exact scale_injective hc ((h u).symm.trans e))
    hΩ h1 h2 (by rwa [← ENNReal.add_div, ← Nat.cast_add]) hν
  rw [returns_box, pairs_eq ν k hk] at h
  have D0 : 0 < (9 ^ ν * 9 ^ ν) ^ (5 * 256) := by positivity
  have cp : 0 < count ν k ^ (5 * 256) * (j * (a + x₂) * 10000) ^ ν := by
    have : 0 < a + x₂ := by omega
    positivity
  refine Nat.le_of_mul_le_mul_right (num.trans ?_) cp
  generalize (9 ^ ν * 9 ^ ν) ^ (5 * 256) = D at *
  generalize count ν k ^ (5 * 256) = c at *
  have r := ENNReal.toReal_mono (by finiteness) h
  rw [← ENNReal.add_div] at r
  simp only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ← Nat.cast_add] at r
  have D1 : (0 : ℝ) < D := by exact_mod_cast D0
  refine (Nat.cast_le (α := ℝ)).1 ?_
  push_cast at r ⊢
  calc _ = ((a : ℝ) / 10000) ^ (2 * ν) * (10000 ^ (2 * ν) * 1000 ^ ν * D) := by rw [div_pow]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right r (by positivity)
    _ = _ := by simp only [div_pow, mul_pow, pow_mul']; field_simp

theorem rows : Rows := by
  intro r hr V X sim Ω hc hΩ hp h1 h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row 750 0 189 1000 _ 208 1320 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 700 0 178 1000 _ 222 1409 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 670 0 169 1000 _ 213 1352 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 640 0 161 1000 _ 201 1276 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 680 0 172 1000 _ 198 1257 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 600 0 152 1000 _ 211 1339 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 520 0 133 1000 _ 189 1200 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 630 0 159 1000 _ 193 1225 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 510 0 129 1000 _ 200 1269 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 590 0 149 1000 _ 208 1320 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 5380 13 74 1058 _ 818 5187 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 3220 13 67 1062 _ 472 2994 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 4860 9 54 1000 _ 791 5016 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact row 4210 9 54 1000 _ 652 4135 X sim Ω hc hΩ hp h1 h2 (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end LowerBounds.Bytes.Early
