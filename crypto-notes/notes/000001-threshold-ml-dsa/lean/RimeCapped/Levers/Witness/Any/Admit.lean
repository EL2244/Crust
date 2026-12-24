import RimeCapped.Levers.Witness.Rows
/-! # The bound on Ω for the vector flat, on up to 40 places of a row -/
noncomputable section
namespace RimeCapped.Levers.Any.Wit
open Classical Finset Function MeasureTheory ProbabilityTheory Real Matrix Common Negacyclic Levers.Row
open RimeCapped.Wit hiding flat auto bit term terms part expo flat_part admissible_of gram_diag gram_all gram_near measurable_form
open Levers.Wit (flat expo part shifts flat_shifts gram_diag gram_all Under measurable_form sum_byRow)
variable {n : ℕ}

theorem shifts_near : ∀ i : Fin 256, i.val < 40 → ∑ j with j.val < 40, |shifts (i - j)| ≤ 71 ∧ ∑ j with j.val < 40, |shifts (i - j)| ^ 2 ≤ 2331 := by
  decide +kernel
theorem gram_near {J : Finset (Fin (n * 256))} (hJ : ∀ p ∈ J, p.modNat.val < 40) (p : Fin (n * 256)) (hp : p ∈ J) :
    ∑ p' ∈ J, |(times n flat * (times n flat)ᵀ) p p'| ≤ 71 ∧ ∑ p' ∈ J, (times n flat * (times n flat)ᵀ) p p' ^ 2 ≤ 2331 := by
  have a := gram_sum flat (|·|) abs_zero (·.val < 40) p
  have b := gram_sum flat (|·| ^ 2) (by simp) (·.val < 40) p
  simp only [flat_shifts, ← Int.cast_abs, abs_ent, sq_abs] at a b
  have s : J ⊆ ({p' | p'.modNat.val < 40} : Finset (Fin (n * 256))) := fun j h => mem_filter.2 ⟨mem_univ _, hJ j h⟩
  obtain ⟨u, v⟩ := shifts_near _ (hJ p hp)
  exact ⟨(sum_le_sum_of_subset_of_nonneg s fun _ _ _ => abs_nonneg _).trans (a.trans_le (by exact_mod_cast u)),
    (sum_le_sum_of_subset_of_nonneg s fun _ _ _ => sq_nonneg _).trans (b.trans_le (by exact_mod_cast v))⟩
/-- One part of the piece, of variance v, with the weights d. -/
theorem flat_part {s : ℝ} (hs : Under s) {J : Finset (Fin (n * 256))} (hJ : ∀ p ∈ J, p.modNat.val < 40) {d : Fin (n * 256) → ℝ} {v k δ t : ℝ} (hv : 0 ≤ v) (hk : 0 ≤ k) (hδ : 0 ≤ δ)
    (hd : ∀ p, 0 ≤ d p ∧ d p ≤ k + if p ∈ J then δ else 0) (L0 : 0 ≤ v * k * s + v * δ * 71 - v * t) (L1 : 2 * (v * k * s + v * δ * 71 - v * t) < 1) :
    ∫⁻ x, .ofReal (exp (∑ p, d p * scale flat x p ^ 2 - t * energy x)) ∂normal n √v ≤
      .ofReal (exp (expo (v * k) (v * δ) (v * t) 48 s 2764 71 2331 (n * 256 : ℕ) #J (v * ∑ p, d p))) := by
  have := part (times n flat) J (d := fun p => v * d p) (mul_nonneg hv hk) (mul_nonneg hv hδ) (by norm_num)
    (fun p => ⟨mul_nonneg hv (hd p).1, (mul_le_mul_of_nonneg_left (hd p).2 hv).trans_eq (by split_ifs <;> ring)⟩) gram_diag
    (hs n) (fun p => (gram_all p).2) (fun p hp => (gram_near hJ p hp).1) (fun p hp => (gram_near hJ p hp).2) L0 L1
  rw [← mul_sum] at this
  rw [normal_scale (measurable_form _ t)]
  refine le_of_eq_of_le (lintegral_congr fun y => ?_) this
  simp only [← times_mulVec, mulVec_smul, energy_eq_dot, smul_dotProduct, dotProduct_smul, Pi.smul_apply, smul_eq_mul, mul_pow, sq_sqrt hv]
  congr 3
  · exact sum_congr rfl fun p _ => by ring
  · rw [← mul_assoc √v, mul_self_sqrt hv]; ring
/-- Ω ≤ Ω₀ from the two parts, on a centred row with V₁° = V₁. -/
theorem admissible_of {s : ℝ} (hs : Under s) {ρ : Row} (hc : ρ.centred = true) (h0 : ρ.V0 = ρ.V1) {I : ρ.Places} (hI : ∀ p ∈ I.1, p.modNat.val < 40) {v1 v2 k1 k2 kW δ : ℝ}
    (σ1 : ρ.σ1 = √v1) (σ2 : ρ.σ2 = √v2) (e1 : k1 = ρ.χ * (1 - ρ.υ1) ^ 2 / ρ.V1) (e2 : k2 = ρ.χ * (1 - ρ.υ2) ^ 2 / ρ.VA)
    (e3 : k2 + δ = ρ.χ * (1 - ρ.υ2) ^ 2 / ρ.VB) (e4 : kW = ρ.χ * (1 - ρ.υ2) ^ 2 / ρ.VW)
    (pos : 0 < ρ.V1 ∧ 0 < ρ.VA ∧ 0 < ρ.VB ∧ 0 < ρ.VW ∧ 0 ≤ v1 ∧ 0 ≤ v2 ∧ 0 ≤ k1 ∧ 0 ≤ kW ∧ kW ≤ k2 ∧ 0 ≤ δ)
    (L1 : 0 ≤ v1 * k1 * s + v1 * 0 * 71 - v1 * ρ.ϑ1 ∧ 2 * (v1 * k1 * s + v1 * 0 * 71 - v1 * ρ.ϑ1) < 1)
    (L2 : 0 ≤ v2 * k2 * s + v2 * δ * 71 - v2 * ρ.ϑ2 ∧ 2 * (v2 * k2 * s + v2 * δ * 71 - v2 * ρ.ϑ2) < 1)
    (sum : ρ.B + expo (v1 * k1) (v1 * 0) (v1 * ρ.ϑ1) 48 s 2764 71 2331 1280 0 (v1 * (1280 * k1)) +
      expo (v2 * k2) (v2 * δ) (v2 * ρ.ϑ2) 48 s 2764 71 2331 1536 (5 * ρ.m) (v2 * (1280 * k2 + 256 * kW + 5 * ρ.m * δ)) ≤ ρ.Ω0) : Admissible I flat := by
  obtain ⟨V1, VA, VB, VW, p1, p2, p3, p4, p5, p6⟩ := pos
  let d : Place → ℝ := fun p => ρ.byRow k2 kW p + if p ∈ I.1 then δ else 0
  have cI : (#I.1 : ℝ) = 5 * ρ.m := by rw [card_places, nR, hc]; simp
  have a := flat_part hs (n := 5) (J := ∅) (by simp) (d := fun _ => k1) p1 p3 le_rfl (fun _ => ⟨p3, by simp⟩) L1.1 L1.2
  have b := flat_part hs (n := 6) hI (d := d) p2 (p4.trans p5) p6 (fun p => by
    simp only [d, byRow]; split_ifs <;> constructor <;> linarith) L2.1 L2.2
  have sd : ∑ p, d p = 1280 * k2 + 256 * kW + 5 * ρ.m * δ := by
    rw [sum_add_distrib, sum_byRow hc, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, cI]
  rw [sd, cI] at b
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, card_empty] at a
  have e (x : Centre) : ENNReal.ofReal (exp (ρ.χ * nu I flat x ^ 2 - ρ.excess x)) = .ofReal (exp ρ.B) *
      (.ofReal (exp (∑ p, k1 * scale flat x.1 p ^ 2 - ρ.ϑ1 * energy x.1)) * .ofReal (exp (∑ p, d p * scale flat x.2 p ^ 2 - ρ.ϑ2 * energy x.2))) := by
    have v (p) : 0 < var I p := by unfold var byRow; split_ifs <;> assumption
    have v' (p) : ρ.var1 p = ρ.V1 := by unfold var1; rw [h0, ite_self]
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, nu, Row.inner, sq_sqrt (add_nonneg
      (sum_nonneg fun i _ => div_nonneg (mul_self_nonneg _) (v' i ▸ V1.le)) (sum_nonneg fun p _ => div_nonneg (mul_self_nonneg _) (v p).le)),
      Row.excess, mul_add, mul_sum, mul_sum]
    have s1 : ∑ i, ρ.χ * ((ρ.shift flat x).1 i * (ρ.shift flat x).1 i / ρ.var1 i) = ∑ p, k1 * scale flat x.1 p ^ 2 := sum_congr rfl fun p _ => by
      simp only [shift, turn, Pi.smul_apply, smul_eq_mul, v', e1]; ring
    have s2 : ∑ p, ρ.χ * ((ρ.shift flat x).2 p * (ρ.shift flat x).2 p / var I p) = ∑ p, d p * scale flat x.2 p ^ 2 := sum_congr rfl fun p _ => by
      simp only [shift, turn, Pi.smul_apply, smul_eq_mul, var, d]
      by_cases hp : p ∈ I.1
      · rw [if_pos hp, if_pos hp, byRow_scored (scored_of_mem I hp), e3]; ring
      · rw [if_neg hp, if_neg hp]; unfold byRow; split_ifs
        · rw [e2]; ring
        · rw [e4]; ring
    rw [s1, s2]
    exact congrArg (fun t => ENNReal.ofReal (exp t)) (by ring)
  rw [Admissible, σ1, σ2]
  simp only [e]
  have : IsProbabilityMeasure (normal 6 √v2) := by unfold normal; infer_instance
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod_mul (measurable_form (fun _ => k1) _).aemeasurable (measurable_form _ _).aemeasurable]
  refine (mul_le_mul_right (mul_le_mul' a b) _).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← exp_add, ← add_assoc]
  refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 (le_of_eq_of_le ?_ sum))
  norm_num

end RimeCapped.Levers.Any.Wit
